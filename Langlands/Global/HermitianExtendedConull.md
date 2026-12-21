# A conull orbit on each rational level

`planeFixersOver` applies `planeFixerClosure` after scalar extension to a
commutative rational algebra. `adelicPlaneFixers` takes the product of
these subgroups at the real place and the finite adeles.

For a normalized family over a simple rational division algebra with
involution of the second kind, a nonempty finite diagonal block and
invertible symmetric diagonal coefficients,
`IsNormalizedPlaneFamily.ae_adelicPlaneFixers` proves that almost every
point on each adelic fiber is the image of the diagonal representative by
inverse evaluation at some element of `adelicPlaneFixers`. This includes
the zero level. `IsNormalizedPlaneFamily.ae_adelicPlaneOrbit` gives the
corresponding assertion for the full group.

The proof extends the method of `HermitianConullOrbit`. The representative
with parameter `planeParameter` has the prescribed level after scalar
extension. On the real fiber the middle coordinate is almost always a
unit by `ae_realPlaneMeasure`. On the finite fiber choose one diagonal
entry. By `IsNormalizedPlaneFamily.ae_isCoprime_pair_det` the two regular
determinants are coprime almost everywhere. A central skew unit from
`exists_skew_baseChange_unit` allows `exists_planeFixerClosure_middle` to
move these points into the unit chart while preserving their level.
`exists_planeFixerClosure_of_middle` supplies transport on that chart at
both factors. Pulling the two almost everywhere assertions back under the
product projections proves the result.
