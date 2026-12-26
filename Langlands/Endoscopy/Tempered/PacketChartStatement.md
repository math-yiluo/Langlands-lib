# Ordered orbital equations on the identity components

`Langlands.Endoscopy.Tempered.PacketChartStatement` is a criterion for
using ordinary orbital integrals on connected groups in the local transfer
comparison of AGIKMS, Appendix D.3–D.4 (arXiv 2410.13504v3). It is derived
from restriction of test functions to the identity components and change of
variables in orbital integrals.

Fix a place `P` and ordered orbital data `O` for its source and its two
endoscopic factors. Assume that the matching relation at `P` is equivalent
to `O.Matches` whenever the source test is supported on `P.H` and the
target test on `P.orderedPair`. This hypothesis concerns **all** such
product-space tests, including sums of pure tensors.

Use the identity coordinates on `P.H` and topological group isomorphisms
`c` and `d` from groups \(H,K\) to the two connected factors. Take three
ordinary transfer data \(T,A,B\) (identity twist), all indexed by
`O.Regular`. For each of the three lists and each regular index,
`TablePlace.ComponentRows` requires an injection from the representatives
of the ordinary datum into the terms of the corresponding row of `O`.
Its image consists precisely of the terms with representative in the
identity component. Each paired term has the given transfer weight.

For a representative \(y\), write \(c\) for the relevant coordinates.
`TablePlace.Moved` requires the paired representative to be
\(w^{-1}c(y)w\) for some \(w\) in the identity component. The map
\([z]\mapsto[w^{-1}c(z)]\) must be a homeomorphism of left quotients
carrying the given quotient measure to that of the paired term. The
stabilizer on the full row side uses the action of the identity component.

The conclusion gives convergence for all three ordinary data and, for
arbitrary Schwartz–Bruhat tests \(f\) on `P.H` and \(s\) on \(H\times K\),
the equivalence of `P.chartMatches` in these coordinates with
\[
  \operatorname{ordinarySum}(T,\gamma,f)
  = (D_{A,\gamma}\otimes D_{B,\gamma})(s)
  \qquad\text{for every }\gamma.
\]
Here \(D\) is the distribution defined by the weighted orbital sum.
Identifying the original matching relation, weights and quotient measures
for any particular endoscopic datum remains a hypothesis of this criterion.
