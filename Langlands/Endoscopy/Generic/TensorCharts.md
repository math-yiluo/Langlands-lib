# Product matching from group equations on the two factors

`TensorChartsStatement` is a local step for the endoscopic product in
AGIKMS, arXiv:2410.13504v3, Appendix D.3, pp. 183–187. It relates the
finite sums of conjugacy class integrals in individual charts to the
product criterion `OrbitalNeighborhoods` used for transfer.

`FactorNeighborhoods` asks for neighborhoods of the identities in all
three groups. Take a source test and a finite list of pairs of factor
tests supported in these neighborhoods. Fix a common scale. Suppose that
at every row index and for every triple of class systems satisfying
`InChartAt`, the source weighted group sum equals the sum over the list
of the products of the two factor group sums. The condition requires
that the source test then match the sum of the tensor tests. The group
matching predicate is a parameter.

Assume the componentwise action on the product, the topological and
module hypotheses of the statement, and that each factor chart has the
identity in its target. At each index require a `TensorRow` with the
tensor of the two row distributions as its value. Given `FactorNeighborhoods`
for dimensions $d,r,s$, the source and these product rows satisfy
`OrbitalNeighborhoods` with the product chart and dimensions $d,r+s$.
