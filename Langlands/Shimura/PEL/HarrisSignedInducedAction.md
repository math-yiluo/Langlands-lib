# The induced action on the signed norm-one group in rank two

Suppose the distinguished real place is the only real place and the rank is
two. The signature is then \((1,1)\). `harrisSignedExchange` lifts the matrix
that exchanges the two signature lines to a real point \(r\) of multiplier
\(-1\). The multiplier-one subgroup \(H\) of the norm-one group has index two.

`harrisSignedInducedAction` transports the holomorphic tensor discrete series
along `harrisNormOneUnitaryChart` to \(H\) and applies `indexTwoInducedAction`.
The space is the Hilbert sum of two copies of the tensor discrete series
space, indexed by the cosets of \(1\) and \(r\). On \(H\) the action is
diagonal. Its first coordinate uses the subgroup action at \(g\), and its
second uses that action at \(rgr^{-1}\). In the chart, the latter conjugation
is conjugation by the exchange matrix.

Continuity follows from continuity of the chart and the open-subgroup
induction theorem. The Hilbert inner product is preserved because the
subgroup action preserves it and the coset action permutes the two
coordinates. The exchange rigidity theorem for the tensor discrete series
rules out bounded intertwiners between the two diagonal actions. Together
with topological irreducibility on \(H\), this gives topological
irreducibility of the induced action.

For square integrability, the open subgroup inherits Haar measure by comap
from the norm-one group. Its image under the chart is a two-sided Haar
measure, so the tensor square-integrability theorem applies. Extending a
subgroup coefficient by zero gives an \(L^2\) function on the norm-one group.
An induced coefficient is the sum of four such coefficients composed with
left or right translations, which preserve the Haar measure by
unimodularity.
