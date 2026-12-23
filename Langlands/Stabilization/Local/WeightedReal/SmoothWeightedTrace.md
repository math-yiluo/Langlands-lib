# Twisted traces on smooth tests for a closed weight

Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§2.7 defines a weighted character on compact-finite tests. Section 5.4
extends it by the estimates of §5.2. `SmoothWeightedTraceStatement`
gives a sufficient condition for the extension at a fixed representation,
using closed operators. The corresponding height integral of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. I,
V.1.2, also needs estimates in the spectral parameters.

Let \(G\) be a real reductive group with its exponential charts and
maximal compact subgroup \(K\). Fix a twisted Hilbert representation
\(\tilde\pi\), admissible on restriction to \(K\), and assume that each
continuous irreducible \(K\)-type of dimension \(d\) has multiplicity at
most \(Cd\) for a common real \(C\). Fix a point \(\delta\) of the
twisted space. A test \(f\) below is written in the chart
\(g\mapsto g\delta\), with a chosen left Haar measure \(\mu\) on \(G\).
Write \(V\) for the representation space and \(F\) for its \(K\)-finite
vectors.

Let \(W:D\to V\) be complex linear on a subspace of \(V\) containing
both \(F\) and the smooth vectors of the ordinary representation \(\pi\).
`IsClosedWeight` requires the graph of \(W\) to be closed in \(V\times V\).
For every smooth compactly supported test put
\[
 I(f)x=\int_G f(g)\pi(g)x\,d\mu(g),\qquad
 A(f)x=W\bigl(I(f)\tilde\pi(\delta)x\bigr).
\]
The statement asserts that \(A(f)\) is bounded and trace class, and that
the two linear maps \(f\mapsto A(f)\) and
\(J:f\mapsto\operatorname{tr}A(f)\) are continuous for `testTopology`,
using operator norm for the first target. On left \(K\)-finite tests,
\(J\) is the finite weighted trace for \(W|_F\). Any continuous linear
form with those values equals \(J\).

The hypotheses leave the closed realization of the intertwining weight
and the multiplicity bound for an induced representation to the
application. The assertion does not impose \(K\)-equivariance on \(W\).
