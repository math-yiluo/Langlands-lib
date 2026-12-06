# Haar measure and central characters in the Harris norm-one matrix chart

In the positive-multiplier range \(3\le n\) or with a real place other than
the distinguished one, the norm-one chart identifies the actual real slice
\(G^1\) with the signature unitary group \(U\).
`harrisNormOneMatrixMeasure` pushes a Borel measure on \(G^1\) forward along
this chart. The topological group equivalence preserves Haar measures, and
its measurable equivalence gives the \(L^2\) test for a function on \(U\)
in terms of its pullback to \(G^1\).

Every real similitude is a positive central scalar times its normalized
point in \(G^1\). Consequently an element of \(G^1\) commutes with the
whole real similitude group if it commutes with \(G^1\).
`harrisNormOneMatrixCenterEquiv` uses this fact to identify \(Z(U)\) with
\(Z(G(\mathbb R))\cap G^1\). Composing a full central character with this
identification and the inclusion into the full centre gives
`harrisNormOneMatrixCentralCharacter`. The central action test on \(G^1\)
is equivalent to the test for the transported action on \(U\) with this
character. A continuous full character gives a continuous matrix
character.

`HarrisNormOneMatrixTestsStatement` records the Haar property and the two
test equivalences. These are formal consequences of the signature chart
in Section 1 of Kottwitz's *On the \(\lambda\)-adic representations
associated to some simple Shimura varieties*, printed pp. 654–655
(PDF pp. 2–3), and the split-centre normalization used for the packet
conditions on printed p. 657 (PDF p. 5).
