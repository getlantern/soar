package soar

import (
	"context"
	"crypto/ecdh"
	"crypto/ed25519"
	"crypto/rand"
	"encoding/binary"
	"net"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

// probeClient builds a client with probing on and no TCP fallback, for tests that drive its
// internals or talk to a local forwarder.
func probeClient(t *testing.T, cfg Config) *Client {
	t.Helper()
	if cfg.TXTProbeAfter == 0 {
		cfg.TXTProbeAfter = 2
	}
	if cfg.TCP == "" {
		cfg.TCP = "off"
	}
	if len(cfg.Resolvers) == 0 {
		cfg.Resolvers = []string{"192.0.2.1:53"}
	}
	return gapClient(t, cfg)
}

// failTXT simulates a TXT query sent at sent that failed at now. Caller holds c.mu.
func failTXT(c *Client, p *path, sent, now time.Time, silent bool) {
	p.inflight++
	q := &pendingQuery{p: p, qtype: typeTXT, sent: sent, deadline: now, errRcode: -1}
	c.failLocked(q, now, false, silent)
}

// pendingProbe returns the path's AAAA probe in flight, or nil.
func pendingProbe(c *Client) *pendingQuery {
	for _, q := range c.pending {
		if q.typeProbe {
			return q
		}
	}
	return nil
}

func questionQType(question []byte) uint16 {
	return binary.BigEndian.Uint16(question[len(question)-4:])
}

// A run of silent TXT timeouts reaches the threshold, sends exactly one AAAA probe even while
// more timeouts arrive, backs off after a failed probe, and stays quiet when nothing new fails.
func TestConsecutiveTXTTimeoutsTriggerOneAAAAProbe(t *testing.T) {
	c := probeClient(t, Config{TXTProbeAfter: 3})
	c.mu.Lock()
	defer c.mu.Unlock()
	establish(c)
	p := c.paths[0]
	p.verified = true
	now := time.Now()
	p.lastTXTAnswer = now.Add(-time.Minute)

	for range 2 {
		failTXT(c, p, now.Add(-time.Second), now, true)
	}
	if p.txtTimeouts != 2 || p.typeProbeDue {
		t.Fatalf("after 2 timeouts: txtTimeouts=%d due=%v", p.txtTimeouts, p.typeProbeDue)
	}
	c.probeTypesLocked(now)
	if pendingProbe(c) != nil {
		t.Fatal("probe sent before TXTProbeAfter was reached")
	}

	failTXT(c, p, now.Add(-time.Second), now, true)
	if !p.typeProbeDue {
		t.Fatalf("threshold reached (txtTimeouts=%d) but no probe due", p.txtTimeouts)
	}
	c.probeTypesLocked(now)
	q := pendingProbe(c)
	if q == nil {
		t.Fatal("no AAAA probe sent at the threshold")
	}
	if q.qtype != typeAAAA || q.hello || !q.typeProbe {
		t.Fatalf("probe = qtype %d hello=%v typeProbe=%v", q.qtype, q.hello, q.typeProbe)
	}
	if got := questionQType(q.question); got != typeAAAA {
		t.Fatalf("probe question QTYPE = %d, want AAAA", got)
	}
	if !p.typeProbing || p.inflight != 1 {
		t.Fatalf("typeProbing=%v inflight=%d, want one probe in flight", p.typeProbing, p.inflight)
	}
	if c.pickPathLocked(now, nil) == p {
		t.Fatal("a path with a type probe in flight was picked for normal queries")
	}

	// Neither another pass nor more TXT timeouts may launch a concurrent probe.
	c.probeTypesLocked(now)
	failTXT(c, p, now.Add(-time.Second), now, true)
	c.probeTypesLocked(now)
	probes := 0
	for _, pq := range c.pending {
		if pq.typeProbe {
			probes++
		}
	}
	if probes != 1 {
		t.Fatalf("%d AAAA probes in flight, want 1", probes)
	}

	// The probe times out: ordinary loss handling, still TXT, and a backoff before retrying.
	now2 := now.Add(time.Second)
	delete(c.pending, q.txn)
	c.failLocked(q, now2, false, false)
	if p.qtype != typeTXT || p.typeProbing || p.typeProbeFails != 1 {
		t.Fatalf("after failed probe: qtype=%d probing=%v fails=%d", p.qtype, p.typeProbing, p.typeProbeFails)
	}
	if want := now2.Add(txtProbeBackoffMin); !p.typeProbeNext.Equal(want) {
		t.Fatalf("typeProbeNext = %v, want %v", p.typeProbeNext, want)
	}
	if p.suspended.After(now2) && p.inflight == 0 && !p.usable(now2) {
		// The last usable path must not stay suspended; that rule is covered elsewhere.
		t.Fatal("only usable path left suspended")
	}
	c.probeTypesLocked(now2.Add(time.Second))
	if pendingProbe(c) != nil {
		t.Fatal("second probe sent before its backoff expired")
	}
	c.probeTypesLocked(now2.Add(txtProbeBackoffMin))
	q2 := pendingProbe(c)
	if q2 == nil {
		t.Fatal("no second probe after the backoff")
	}
	now3 := now2.Add(txtProbeBackoffMin + time.Second)
	delete(c.pending, q2.txn)
	c.failLocked(q2, now3, false, false)
	if p.typeProbeFails != 2 || p.typeProbeNext.Sub(now3) != 2*txtProbeBackoffMin {
		t.Fatalf("second failure: fails=%d next=%v", p.typeProbeFails, p.typeProbeNext.Sub(now3))
	}
	c.probeTypesLocked(now3.Add(time.Hour))
	if pendingProbe(c) != nil {
		t.Fatal("probe sent without a new TXT timeout arming it")
	}
}

// Scattered loss with several queries in flight makes several expire together even though other
// TXT queries sent around them were answered. Those stale expiries must not count as consecutive
// silent timeouts; only a suffix of queries sent after the last authenticated answer does.
func TestScatteredTXTExpiriesDoNotTriggerProbe(t *testing.T) {
	c := probeClient(t, Config{TXTProbeAfter: 3})
	c.mu.Lock()
	defer c.mu.Unlock()
	establish(c)
	p := c.paths[0]
	p.verified = true
	base := time.Now()
	p.lastTXTAnswer = base

	// Four queries sent together; three are answered, one is lost. The answer arrives after the
	// query was sent, so its expiry is not part of a run of unanswered queries.
	t0 := base.Add(time.Second)
	p.onSuccess(t0.Add(10*time.Millisecond), 10*time.Millisecond, c.cfg.MaxPathWindow)
	p.noteTXTAnswer(typeTXT, t0.Add(10*time.Millisecond))
	failTXT(c, p, t0, t0.Add(200*time.Millisecond), true)
	if p.txtTimeouts != 0 || p.typeProbeDue {
		t.Fatalf("a loss sent before the last answer counted: txtTimeouts=%d due=%v", p.txtTimeouts, p.typeProbeDue)
	}
	c.probeTypesLocked(t0.Add(200 * time.Millisecond))
	if pendingProbe(c) != nil {
		t.Fatal("probe sent for scattered loss")
	}

	// An error response for a query of the current run resets the count.
	t1 := t0.Add(time.Second)
	p.lastTXTAnswer = t1.Add(-time.Second)
	failTXT(c, p, t1.Add(-100*time.Millisecond), t1, true)
	if p.txtTimeouts != 1 {
		t.Fatalf("txtTimeouts = %d, want 1", p.txtTimeouts)
	}
	failTXT(c, p, t1.Add(-50*time.Millisecond), t1, false)
	if p.txtTimeouts != 0 || p.typeProbeDue {
		t.Fatalf("a non-silent failure did not reset the run: txtTimeouts=%d due=%v", p.txtTimeouts, p.typeProbeDue)
	}

	// Three queries sent after the last authenticated answer all time out: that is a run.
	t2 := t1.Add(time.Second)
	for i := range 3 {
		failTXT(c, p, t2.Add(time.Duration(i)*time.Millisecond), t2.Add(time.Second), true)
	}
	if !p.typeProbeDue || p.txtTimeouts != 3 {
		t.Fatalf("run of 3 sent-after-answer timeouts: txtTimeouts=%d due=%v", p.txtTimeouts, p.typeProbeDue)
	}
}

// REFUSED to an AAAA probe must not switch the path (the probe tested AAAA itself); only REFUSED
// to TXT does.
func TestRefusedAAAAProbeDoesNotSwitch(t *testing.T) {
	c := probeClient(t, Config{TXTProbeAfter: 1})
	c.mu.Lock()
	defer c.mu.Unlock()
	establish(c)
	p := c.paths[0]
	p.verified = true
	now := time.Now()
	p.lastTXTAnswer = now.Add(-time.Minute)
	failTXT(c, p, now.Add(-time.Second), now, true)
	c.probeTypesLocked(now)
	q := pendingProbe(c)
	if q == nil {
		t.Fatal("no probe sent")
	}
	delete(c.pending, q.txn)
	c.failLocked(q, now.Add(time.Second), true, false)
	if p.qtype != typeTXT {
		t.Fatalf("refused AAAA probe switched path to qtype %d", p.qtype)
	}
	if p.consec < 2 || p.typeProbing || p.typeProbeFails != 1 {
		t.Fatalf("consec=%d probing=%v fails=%d", p.consec, p.typeProbing, p.typeProbeFails)
	}
}

// REFUSED to TXT still switches immediately at the deadline, resets the loss window completely,
// and reports AAAA in PathStats.
func TestRefusedTXTSwitchesToAAAA(t *testing.T) {
	c := probeClient(t, Config{})
	c.mu.Lock()
	establish(c)
	p := c.paths[0]
	p.verified = true
	now := time.Now()
	for range 5 {
		p.record(true)
	}
	p.consec = 4
	p.inflight++
	q := &pendingQuery{p: p, qtype: typeTXT, sent: now.Add(-time.Second), deadline: now, errRcode: rcodeRefused}
	c.failLocked(q, now, true, false)
	qtype, outN, outIdx, consec, suspended, due := p.qtype, p.outN, p.outIdx, p.consec, p.suspended, p.typeProbeDue
	c.mu.Unlock()
	if qtype != typeAAAA || outN != 0 || outIdx != 0 || consec != 0 || !suspended.IsZero() || due {
		t.Fatalf("qtype=%d outN=%d outIdx=%d consec=%d suspended=%v due=%v", qtype, outN, outIdx, consec, suspended, due)
	}
	if st := c.PathStats(); len(st) != 1 || st[0].RecordType != "AAAA" {
		t.Fatalf("PathStats = %+v", st)
	}
}

// Before a session exists the probe is an AAAA hello. A forged reply doesn't establish or switch;
// a late valid reply doesn't switch; an on-time valid reply authenticates, establishes, and
// switches the path to AAAA.
func TestHelloProbeAuthentication(t *testing.T) {
	pub, priv, _ := ed25519.GenerateKey(rand.Reader)
	setup := func(t *testing.T) (*Client, *clientSession, *path, *pendingQuery, time.Time) {
		t.Helper()
		c, err := NewClient(Config{Zone: testZone, ServerKey: pub, Resolvers: []string{"192.0.2.1:53"}, TCP: "off", TXTProbeAfter: 2})
		if err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { c.Close() })
		c.mu.Lock()
		t.Cleanup(func() { c.mu.Unlock() })
		eph, _ := ecdh.X25519().GenerateKey(rand.Reader)
		cs := &clientSession{eph: eph, ready: make(chan struct{})}
		c.sess = cs
		p := c.paths[0]
		now := time.Now()
		for range 2 {
			p.inflight++
			q := &pendingQuery{p: p, sess: cs, hello: true, qtype: typeTXT, sent: now.Add(-time.Second), deadline: now, errRcode: -1}
			c.failLocked(q, now, false, true)
		}
		c.probeTypesLocked(now)
		q := pendingProbe(c)
		if q == nil {
			t.Fatal("no hello probe sent")
		}
		return c, cs, p, q, now
	}

	t.Run("forged then late", func(t *testing.T) {
		c, cs, p, q, now := setup(t)
		if !q.hello || q.qtype != typeAAAA || q.sess != cs || questionQType(q.question) != typeAAAA {
			t.Fatalf("hello probe: hello=%v qtype=%d", q.hello, q.qtype)
		}
		if !p.typeProbing || !p.lastHello.Equal(now) || !cs.firstHello.Equal(now) {
			t.Fatalf("probe state: probing=%v lastHello=%v firstHello=%v", p.typeProbing, p.lastHello, cs.firstHello)
		}
		reply, _, _, err := serverHello(priv, cs.eph.PublicKey().Bytes(), 7)
		if err != nil {
			t.Fatal(err)
		}
		forged := append([]byte(nil), reply...)
		forged[len(forged)-1] ^= 0xff
		c.onHelloLocked(q, forged, now)
		if p.qtype != typeTXT || cs.established || !p.typeProbing || c.pending[q.txn] != q {
			t.Fatalf("forged hello reply changed state: qtype=%d established=%v probing=%v", p.qtype, cs.established, p.typeProbing)
		}

		// The probe expires, then its valid answer arrives late: no switch.
		late := now.Add(time.Second)
		q.expired = true
		c.failLocked(q, late, false, false)
		if p.typeProbing || p.typeProbeFails != 1 || p.qtype != typeTXT {
			t.Fatalf("after probe timeout: qtype=%d probing=%v fails=%d", p.qtype, p.typeProbing, p.typeProbeFails)
		}
		c.onHelloLocked(q, reply, late.Add(time.Second))
		if p.qtype != typeTXT {
			t.Fatalf("late hello probe reply switched qtype to %d", p.qtype)
		}
		if _, ok := c.pending[q.txn]; ok {
			t.Fatal("late answer left the probe pending")
		}
	})

	t.Run("after deadline before expiry bookkeeping", func(t *testing.T) {
		c, cs, p, q, _ := setup(t)
		reply, _, _, err := serverHello(priv, cs.eph.PublicKey().Bytes(), 9)
		if err != nil {
			t.Fatal(err)
		}
		c.onHelloLocked(q, reply, q.deadline.Add(time.Millisecond))
		if p.qtype != typeTXT || p.typeProbing || p.typeProbeFails != 1 {
			t.Fatalf("reply after deadline: qtype=%d probing=%v fails=%d", p.qtype, p.typeProbing, p.typeProbeFails)
		}
		if p.typeProbeNext.IsZero() {
			t.Fatal("late probe reply set no backoff")
		}
	})

	t.Run("on time valid", func(t *testing.T) {
		c, cs, p, q, now := setup(t)
		reply, _, _, err := serverHello(priv, cs.eph.PublicKey().Bytes(), 8)
		if err != nil {
			t.Fatal(err)
		}
		c.onHelloLocked(q, reply, now.Add(50*time.Millisecond))
		if p.qtype != typeAAAA || p.typeProbing || !p.verified {
			t.Fatalf("valid hello probe: qtype=%d probing=%v verified=%v", p.qtype, p.typeProbing, p.verified)
		}
		if !cs.established || cs.session == nil {
			t.Fatal("valid hello probe did not establish the session")
		}
		if _, ok := c.pending[q.txn]; ok {
			t.Fatal("valid hello probe answer left query pending")
		}
	})
}

// On an established session the probe is a sealed data query; a forged answer fails
// authentication and leaves the path on TXT, a valid one switches it, and a late valid one
// doesn't.
func TestDataProbeAuthentication(t *testing.T) {
	setup := func(t *testing.T) (*Client, *clientSession, *path, *pendingQuery, *packetCipher, time.Time) {
		t.Helper()
		_, priv, _ := ed25519.GenerateKey(rand.Reader)
		eph, _ := ecdh.X25519().GenerateKey(rand.Reader)
		_, up, down, err := serverHello(priv, eph.PublicKey().Bytes(), 42)
		if err != nil {
			t.Fatal(err)
		}
		c := probeClient(t, Config{TXTProbeAfter: 1})
		c.mu.Lock()
		t.Cleanup(func() { c.mu.Unlock() })
		cs := &clientSession{ready: make(chan struct{}), established: true, sid: 42, eph: eph}
		cs.session = newSession(true, streamConfig{StreamWindow: 1 << 16, SendBuffer: 1 << 16, MaxStreams: 4}, up, down)
		close(cs.ready)
		c.sess = cs
		p := c.paths[0]
		p.verified = true
		now := time.Now()
		p.lastTXTAnswer = now.Add(-time.Minute)
		failTXT(c, p, now.Add(-time.Second), now, true)
		c.probeTypesLocked(now)
		q := pendingProbe(c)
		if q == nil {
			t.Fatal("no data probe sent")
		}
		return c, cs, p, q, down, now
	}
	answer := func(q *pendingQuery, payload []byte) []byte {
		return appendAnswer(nil, &query{txn: q.txn, question: q.question, qtype: typeAAAA}, rcodeOK, payload)
	}

	t.Run("forged then valid", func(t *testing.T) {
		c, _, p, q, down, _ := setup(t)
		if q.hello || q.qtype != typeAAAA || questionQType(q.question) != typeAAAA {
			t.Fatalf("data probe: hello=%v qtype=%d", q.hello, q.qtype)
		}
		good := down.sealDown(0, q.pn, []byte{0, 0, 0, 0, 0, 0})
		forged := append([]byte(nil), good...)
		forged[len(forged)-1] ^= 0x01
		c.mu.Unlock()
		c.onAnswer(answer(q, forged))
		c.mu.Lock()
		if p.qtype != typeTXT || !p.typeProbing || pendingProbe(c) == nil {
			t.Fatalf("forged data probe answer changed state: qtype=%d probing=%v", p.qtype, p.typeProbing)
		}
		c.mu.Unlock()
		c.onAnswer(answer(q, good))
		c.mu.Lock()
		if p.qtype != typeAAAA || p.typeProbing || p.inflight != 0 {
			t.Fatalf("valid data probe answer: qtype=%d probing=%v inflight=%d", p.qtype, p.typeProbing, p.inflight)
		}
		if pendingProbe(c) != nil {
			t.Fatal("valid probe answer left the probe pending")
		}
	})

	t.Run("reply after deadline before expiry bookkeeping", func(t *testing.T) {
		c, _, p, q, down, _ := setup(t)
		good := down.sealDown(0, q.pn, []byte{0, 0, 0, 0, 0, 0})
		q.deadline = time.Now().Add(-time.Millisecond)
		c.mu.Unlock()
		c.onAnswer(answer(q, good))
		c.mu.Lock()
		if p.qtype != typeTXT || p.typeProbing || p.typeProbeFails != 1 {
			t.Fatalf("reply after deadline: qtype=%d probing=%v fails=%d", p.qtype, p.typeProbing, p.typeProbeFails)
		}
		if p.typeProbeNext.IsZero() || pendingProbe(c) != nil {
			t.Fatalf("late probe reply: next=%v probePending=%v", p.typeProbeNext, pendingProbe(c) != nil)
		}
	})

	t.Run("late valid", func(t *testing.T) {
		c, _, p, q, down, now := setup(t)
		good := down.sealDown(0, q.pn, []byte{0, 0, 0, 0, 0, 0})
		q.expired = true
		c.failLocked(q, now.Add(time.Second), false, false)
		c.mu.Unlock()
		c.onAnswer(answer(q, good))
		c.mu.Lock()
		if p.qtype != typeTXT {
			t.Fatalf("late data probe answer switched qtype to %d", p.qtype)
		}
		if p.typeProbing || p.typeProbeFails != 1 {
			t.Fatalf("probing=%v fails=%d", p.typeProbing, p.typeProbeFails)
		}
	})
}

// A late but authenticated TXT answer still proves TXT works (slowly), so it clears silent-drop
// suspicion and becomes the cut-off: expiries of queries sent before it don't count toward a new
// run.
func TestLateAuthenticatedTXTAnswerResetsSuspicion(t *testing.T) {
	t.Run("hello", func(t *testing.T) {
		pub, priv, _ := ed25519.GenerateKey(rand.Reader)
		c, err := NewClient(Config{Zone: testZone, ServerKey: pub, Resolvers: []string{"192.0.2.1:53"}, TCP: "off", TXTProbeAfter: 2})
		if err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { c.Close() })
		c.mu.Lock()
		t.Cleanup(func() { c.mu.Unlock() })
		eph, _ := ecdh.X25519().GenerateKey(rand.Reader)
		cs := &clientSession{eph: eph, ready: make(chan struct{})}
		c.sess = cs
		p := c.paths[0]
		now := time.Now()
		for range 2 {
			p.inflight++
			q := &pendingQuery{p: p, sess: cs, hello: true, qtype: typeTXT, sent: now.Add(-time.Second), deadline: now, errRcode: -1}
			c.failLocked(q, now, false, true)
		}
		if p.txtTimeouts != 2 || !p.typeProbeDue {
			t.Fatalf("before late answer: txtTimeouts=%d due=%v", p.txtTimeouts, p.typeProbeDue)
		}
		reply, _, _, err := serverHello(priv, eph.PublicKey().Bytes(), 3)
		if err != nil {
			t.Fatal(err)
		}
		oldSent := now.Add(-2 * time.Second)
		late := now.Add(time.Second)
		q := &pendingQuery{txn: 9, p: p, sess: cs, hello: true, qtype: typeTXT, sent: oldSent, deadline: now, expired: true, errRcode: -1}
		c.onHelloLocked(q, reply, late)
		if p.txtTimeouts != 0 || p.typeProbeDue || !p.lastTXTAnswer.Equal(late) {
			t.Fatalf("after late TXT hello answer: txtTimeouts=%d due=%v lastTXTAnswer=%v", p.txtTimeouts, p.typeProbeDue, p.lastTXTAnswer)
		}
		failTXT(c, p, oldSent, late.Add(time.Second), true)
		if p.txtTimeouts != 0 || p.typeProbeDue {
			t.Fatalf("expiry sent before the late answer counted: txtTimeouts=%d due=%v", p.txtTimeouts, p.typeProbeDue)
		}
		failTXT(c, p, late.Add(time.Millisecond), late.Add(2*time.Second), true)
		if p.txtTimeouts != 1 {
			t.Fatalf("expiry sent after the late answer: txtTimeouts=%d, want 1", p.txtTimeouts)
		}
	})

	t.Run("data", func(t *testing.T) {
		_, priv, _ := ed25519.GenerateKey(rand.Reader)
		eph, _ := ecdh.X25519().GenerateKey(rand.Reader)
		_, up, down, err := serverHello(priv, eph.PublicKey().Bytes(), 5)
		if err != nil {
			t.Fatal(err)
		}
		c := probeClient(t, Config{TXTProbeAfter: 2})
		c.mu.Lock()
		t.Cleanup(func() { c.mu.Unlock() })
		cs := &clientSession{ready: make(chan struct{}), established: true, sid: 5, eph: eph}
		cs.session = newSession(true, streamConfig{StreamWindow: 1 << 16, SendBuffer: 1 << 16, MaxStreams: 4}, up, down)
		close(cs.ready)
		c.sess = cs
		p := c.paths[0]
		p.verified = true
		now := time.Now()
		for range 2 {
			failTXT(c, p, now.Add(-time.Second), now, true)
		}
		if p.txtTimeouts != 2 || !p.typeProbeDue {
			t.Fatalf("before late answer: txtTimeouts=%d due=%v", p.txtTimeouts, p.typeProbeDue)
		}
		z, _ := parseZone(testZone)
		pq, err := parseQuery(appendQuery(nil, 0x4242, make([]byte, 16), z, typeTXT, 1232), z)
		if err != nil {
			t.Fatal(err)
		}
		oldSent := now.Add(-2 * time.Second)
		p.inflight++
		q := &pendingQuery{txn: pq.txn, p: p, sess: cs, question: pq.question, pn: 1, qtype: typeTXT, sent: oldSent, deadline: now, expired: true, errRcode: -1}
		c.pending[q.txn] = q
		msg := appendAnswer(nil, pq, rcodeOK, down.sealDown(0, q.pn, []byte{0, 0, 0, 0, 0, 0}))
		c.mu.Unlock()
		c.onAnswer(msg)
		c.mu.Lock()
		if p.txtTimeouts != 0 || p.typeProbeDue || p.lastTXTAnswer.IsZero() {
			t.Fatalf("after late TXT data answer: txtTimeouts=%d due=%v lastTXTAnswer=%v", p.txtTimeouts, p.typeProbeDue, p.lastTXTAnswer)
		}
		late := time.Now()
		failTXT(c, p, oldSent, late.Add(time.Second), true)
		if p.txtTimeouts != 0 || p.typeProbeDue {
			t.Fatalf("expiry sent before the late answer counted: txtTimeouts=%d due=%v", p.txtTimeouts, p.typeProbeDue)
		}
		failTXT(c, p, late.Add(time.Millisecond), late.Add(2*time.Second), true)
		if p.txtTimeouts != 1 {
			t.Fatalf("expiry sent after the late answer: txtTimeouts=%d, want 1", p.txtTimeouts)
		}
	})
}

// A failed AAAA probe is an ordinary loss: it counts toward discovery's verdict and a candidate
// that never answers is still pruned after the late grace.
func TestAAAAProbeFailureKeepsDiscoveryBehavior(t *testing.T) {
	c := probeClient(t, Config{TXTProbeAfter: 2})
	c.mu.Lock()
	defer c.mu.Unlock()
	enableDiscovery(c, 2, "192.0.2.2:53")
	now := time.Now()
	c.paths[0].verified = true
	c.discoverLocked(now)
	if len(c.paths) != 2 || !c.paths[1].candidate {
		t.Fatalf("no candidate added: %d paths", len(c.paths))
	}
	cand := c.paths[1]
	establish(c)
	for range 2 {
		failTXT(c, cand, now.Add(-time.Second), now, true)
	}
	if !cand.typeProbeDue {
		t.Fatal("candidate did not arm a probe")
	}
	c.probeTypesLocked(now)
	q := pendingProbe(c)
	if q == nil || q.p != cand {
		t.Fatal("no probe sent on the candidate")
	}
	now2 := now.Add(time.Second)
	delete(c.pending, q.txn)
	c.failLocked(q, now2, false, false)
	if cand.qtype != typeTXT || cand.typeProbeDue || cand.outN < 3 || cand.inflight != 0 {
		t.Fatalf("candidate after failed probe: qtype=%d due=%v outN=%d inflight=%d", cand.qtype, cand.typeProbeDue, cand.outN, cand.inflight)
	}
	c.discoverLocked(now2)
	if len(c.paths) != 2 {
		t.Fatal("candidate dropped before the late grace")
	}
	c.discoverLocked(now2.Add(lateGrace))
	for _, p := range c.paths {
		if p == cand {
			t.Fatal("dead candidate outlived the late grace after its AAAA probe failed")
		}
	}
}

// filterForwarder sits between a client and the real server and drops, refuses or forges queries
// by QTYPE, counting what it saw.
type filterForwarder struct {
	addr string

	txt, aaaa, droppedTXT atomic.Int64
	dropTXT               atomic.Bool
	dropAAAA              atomic.Bool
	refuseTXT             atomic.Bool
	forgeAAAA             atomic.Bool

	mu        sync.Mutex
	txtN      int
	dropEvery int
	client    net.Addr
}

func startFilterForwarder(t *testing.T, server string) *filterForwarder {
	t.Helper()
	front, err := net.ListenPacket("udp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	back, err := net.ListenPacket("udp", "127.0.0.1:0")
	if err != nil {
		front.Close()
		t.Fatal(err)
	}
	t.Cleanup(func() { front.Close(); back.Close() })
	saddr, err := net.ResolveUDPAddr("udp", server)
	if err != nil {
		t.Fatal(err)
	}
	f := &filterForwarder{addr: front.LocalAddr().String()}
	forgedPayload := make([]byte, helloReplyLen)
	go func() {
		buf := make([]byte, 4096)
		for {
			n, from, err := front.ReadFrom(buf)
			if err != nil {
				return
			}
			msg := append([]byte(nil), buf[:n]...)
			q, err := parseQuery(msg, zone{})
			if err != nil {
				continue
			}
			f.mu.Lock()
			f.client = from
			f.mu.Unlock()
			switch q.qtype {
			case typeTXT:
				f.txt.Add(1)
				f.mu.Lock()
				f.txtN++
				scattered := f.dropEvery > 0 && f.txtN%f.dropEvery == 0
				f.mu.Unlock()
				switch {
				case f.dropTXT.Load() || scattered:
					f.droppedTXT.Add(1)
				case f.refuseTXT.Load():
					front.WriteTo(appendAnswer(nil, q, rcodeRefused, nil), from)
				default:
					back.WriteTo(msg, saddr)
				}
			case typeAAAA:
				f.aaaa.Add(1)
				switch {
				case f.dropAAAA.Load():
				case f.forgeAAAA.Load():
					front.WriteTo(appendAnswer(nil, q, rcodeOK, forgedPayload), from)
				default:
					back.WriteTo(msg, saddr)
				}
			default:
				back.WriteTo(msg, saddr)
			}
		}
	}()
	go func() {
		buf := make([]byte, 4096)
		for {
			n, _, err := back.ReadFrom(buf)
			if err != nil {
				return
			}
			f.mu.Lock()
			to := f.client
			f.mu.Unlock()
			if to != nil {
				front.WriteTo(append([]byte(nil), buf[:n]...), to)
			}
		}
	}()
	return f
}

func (f *filterForwarder) setDropEvery(n int) {
	f.mu.Lock()
	f.dropEvery = n
	f.mu.Unlock()
}

func pathRecordType(c *Client) string {
	st := c.PathStats()
	if len(st) == 0 {
		return ""
	}
	return st[0].RecordType
}

// REFUSED to TXT switches the path to AAAA after the trusted deadline, as before.
func TestRefusedTXTFallsBackToAAAA(t *testing.T) {
	srv, pub := startServer(t)
	origin := startOrigin(t)
	f := startFilterForwarder(t, srv)
	f.refuseTXT.Store(true)
	c, err := NewClient(Config{Zone: testZone, ServerKey: pub, Resolvers: []string{f.addr}, TCP: "off", TXTProbeAfter: 2})
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	fetch(t, c, origin, 20<<10)
	if got := pathRecordType(c); got != "AAAA" {
		t.Fatalf("record type = %s, want AAAA after TXT REFUSED", got)
	}
	if f.txt.Load() == 0 || f.aaaa.Load() == 0 {
		t.Fatalf("txt=%d aaaa=%d queries seen", f.txt.Load(), f.aaaa.Load())
	}
}

// TXT silently dropped from the start (including the hello): after the threshold the AAAA hello
// probe is answered and the path carries the tunnel over AAAA.
func TestSilentTXTDropFallsBackToAAAA(t *testing.T) {
	srv, pub := startServer(t)
	origin := startOrigin(t)
	f := startFilterForwarder(t, srv)
	f.dropTXT.Store(true)
	c, err := NewClient(Config{Zone: testZone, ServerKey: pub, Resolvers: []string{f.addr}, TCP: "off", TXTProbeAfter: 2})
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	fetch(t, c, origin, 20<<10)
	if got := pathRecordType(c); got != "AAAA" {
		t.Fatalf("record type = %s, want AAAA after silent TXT drop", got)
	}
	if f.txt.Load() < 2 || f.aaaa.Load() == 0 {
		t.Fatalf("txt=%d aaaa=%d queries seen", f.txt.Load(), f.aaaa.Load())
	}
}

// TXT starts being silently dropped on an established session: TXT queries time out, the sealed
// AAAA probe is answered, and the transfer finishes over AAAA.
func TestSilentTXTDropMidSessionFallsBackToAAAA(t *testing.T) {
	srv, pub := startServer(t)
	origin := startOrigin(t)
	f := startFilterForwarder(t, srv)
	c, err := NewClient(Config{Zone: testZone, ServerKey: pub, Resolvers: []string{f.addr}, TCP: "off", TXTProbeAfter: 2})
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	fetch(t, c, origin, 4<<10)
	if got := pathRecordType(c); got != "TXT" {
		t.Fatalf("record type before drop = %s, want TXT", got)
	}
	f.dropTXT.Store(true)
	before := f.aaaa.Load()
	fetch(t, c, origin, 20<<10)
	if got := pathRecordType(c); got != "AAAA" {
		t.Fatalf("record type = %s, want AAAA after mid-session silent drop", got)
	}
	if f.aaaa.Load() <= before {
		t.Fatal("no AAAA query went out")
	}
}

// When AAAA also times out, the path stays on TXT and the probe is not repeated on every query.
func TestSilentDropBothTypesStaysTXTAndBacksOff(t *testing.T) {
	srv, pub := startServer(t)
	origin := startOrigin(t)
	f := startFilterForwarder(t, srv)
	f.dropTXT.Store(true)
	f.dropAAAA.Store(true)
	c, err := NewClient(Config{Zone: testZone, ServerKey: pub, Resolvers: []string{f.addr}, TCP: "off", TXTProbeAfter: 2})
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
	defer cancel()
	if _, err := c.DialContext(ctx, "tcp", origin); err == nil {
		t.Fatal("dial succeeded with every query dropped")
	}
	if got := pathRecordType(c); got != "TXT" {
		t.Fatalf("record type = %s, want TXT when AAAA also times out", got)
	}
	if n := f.aaaa.Load(); n != 1 {
		t.Fatalf("AAAA probes = %d in 5s, want exactly 1 (threshold 2, then backoff)", n)
	}
	if c.Established() {
		t.Fatal("session established with every query dropped")
	}
}

// Forged AAAA answers have no valid server signature: they must not switch the path or
// establish a session.
func TestForgedAAAAProbeAnswerDoesNotSwitch(t *testing.T) {
	srv, pub := startServer(t)
	origin := startOrigin(t)
	f := startFilterForwarder(t, srv)
	f.dropTXT.Store(true)
	f.forgeAAAA.Store(true)
	c, err := NewClient(Config{Zone: testZone, ServerKey: pub, Resolvers: []string{f.addr}, TCP: "off", TXTProbeAfter: 2})
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	ctx, cancel := context.WithTimeout(context.Background(), 3500*time.Millisecond)
	defer cancel()
	_, _ = c.DialContext(ctx, "tcp", origin)
	if got := pathRecordType(c); got != "TXT" {
		t.Fatalf("record type = %s, want TXT after forged AAAA probe reply", got)
	}
	if f.aaaa.Load() == 0 {
		t.Fatal("no AAAA probe was sent")
	}
	if c.Established() {
		t.Fatal("forged hello reply established a session")
	}
}

// Scattered losses of TXT queries (every 4th query dropped, never a run of silent timeouts) must
// not trigger the AAAA fallback.
func TestScatteredTXTLossDoesNotFallBack(t *testing.T) {
	srv, pub := startServer(t)
	origin := startOrigin(t)
	f := startFilterForwarder(t, srv)
	f.setDropEvery(4)
	c, err := NewClient(Config{Zone: testZone, ServerKey: pub, Resolvers: []string{f.addr}, TCP: "off", TXTProbeAfter: 3})
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	fetch(t, c, origin, 20<<10)
	if got := pathRecordType(c); got != "TXT" {
		t.Fatalf("record type = %s, want TXT under scattered loss", got)
	}
	if n := f.aaaa.Load(); n != 0 {
		t.Fatalf("%d AAAA probes sent under scattered loss, want 0", n)
	}
	if f.droppedTXT.Load() == 0 {
		t.Fatal("test dropped no TXT queries; the loss pattern never ran")
	}
}
