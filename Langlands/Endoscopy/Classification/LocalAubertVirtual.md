# Virtual characters from resolutions on the identity component

The signed character comparison used in AGIKMS, §5.4, Theorem 5.4.1
(pp. 102–103), involves a test on a specified component of a classical group.
The construction here gives a sufficient criterion for that comparison in
the local packet table. It separates the action on a terminal quotient from
the alternating trace computation. The criterion is internal to the formalization.

Write \(L\) for the full group, \(H\) for its open identity subgroup,
\(\rho\) for the chosen model of an admissible irreducible class of \(L\),
and \(tH\) for the component. `LocalGroup.ComponentResolution` takes a
trace diagram of \(H\) with an equivariant surjection \(q\) in degree \(m\)
onto the **whole** restriction of \(\rho\). It requires exactness below
\(m\) and equality of the incoming boundaries with \(\ker q\). The terminal
operator \(T\) intertwines the action with conjugation by \(t\).

For a prescribed scalar \(\beta\), one tests the quotient operator on
lifts of \(\rho(s)y\) for one nonzero \(y\), where the sets \(Hs\) cover
\(L\). The required equality on these lifts is
\[
 qTv=(-1)^m\beta\,\rho(t)qv.
\]
`on_quotient` extends the equality to every lift. Vectors all of whose
translates have such a lift form an \(L\)-subrepresentation. The twisted
intertwining identity propagates the test along each \(Hs\), so the
subrepresentation contains \(y\). Irreducibility for \(L\) makes it the
whole space. Exactness and preservation of boundaries by the diagram
operator give independence of the lift. In particular the restriction to
\(H\) can be reducible.

`euler_eq` computes the alternating trace with the Haar measure on \(L\)
pulled back along \(H\hookrightarrow L\). The alternating sum leaves
the quotient trace with coefficient \((-1)^m\), cancelling the same
factor in the operator. The coset restriction formula identifies the
remaining trace with \(\beta\) times the full character on the left
translate by \(t\) of the zero extension of the test.

`PacketTable.AubertFamily.Resolved` requires these data for each source
occurrence and component representative, with the family dual and sign.
It also requires that the virtual distribution on the translated tests
be given by the alternating trace. `Resolved.virtual` proves the signed
character equality on all supported tests. For the identity coset, restrict
the test to \(H\) and use vanishing off \(H\) to recover it by zero
extension. On the outer even orthogonal coset, a representative outside
the plus submodule forces a nonempty block index and hence positive degree.
The outer coset chart then recovers the test. The existence of the
resolutions and their identification with the virtual distributions
remain hypotheses.
