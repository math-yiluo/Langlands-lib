# Associated tests on real factors of an adelic norm fibre

`IsRealFactorChart` asks that a chart at an infinite place of the CM field
intertwine the division twist with the signature twist and agree on rational
points with the signature chart at a real embedding of the base field.
`HasAssociatedRealFactors` requires such a chart in the factorization set for
each real embedding, with a bi-invariant Haar measure on the complex group
and an associated unitary test for the transported division test.

## Results

* `isAlgebraPlaceChart_of_realFactorChart` evaluates at a rational point.
  The centre compatibility of the signature chart gives the reduced
  characteristic polynomial mapped along the specified complex embedding.
* `twistedNorm_realFactorChart_of_fibre` identifies the twisted norm of every
  adelic point in the fibre of a rational unit with the chart image of that
  unit's twisted norm. Indeed the adelic product of the point with its twist
  is rational, as seen in the tensor coordinates by scalar extension.
* `hasObstructedRealFactor_of_no_unitary_conj` assumes a regular norm,
  quasi-splitness at nonsplit finite places and associated real factors.
  If the norm has no rational unitary conjugate, the real obstruction theorem
  supplies a real embedding. The preceding identity transfers both the
  obstruction and regularity to the local twisted norm at every point of the
  fibre. Invariance of the real matrix trace under the signature involution
  gives the required twisted measure data.
* `hasAlgebraChartTwistedData_of_realFactorChart` combines the polynomial
  comparison and the same measure construction with elliptic orbital integral
  identities at a designated factor and a real place of the fixed field over
  the same base place. Both the identities and the real place are hypotheses.

## Origin

These are consequences of `realFactorsEquiv_point`,
`FiniteUnitary.reducedCharpoly_eq_of_centerCompatibleChart`,
`twistedNorm_chart_atPlace`, `exists_realNormObstruction_of_no_unitary_conj`
and `complexPlaceTwistedData_of_regular`. They connect the signature charts
to the hypotheses of the twisted geometric expansion.
