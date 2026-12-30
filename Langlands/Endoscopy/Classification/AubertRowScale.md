# Moving the index correction into the principal transfer factor

`Transfers.row` in `LocalIndex` passes from a matching relation in the subgroup normalization to the row convention. In the principal relation it leaves the twisted test unchanged and multiplies the connected test by the reciprocal of `PacketTable.correction`. The correction is two at the split even orthogonal index of degree zero and one elsewhere.

`Rational.MatchingData.scaledFactors` multiplies every factor by the same complex unit. The scalar cancels in the bifactor ratio. Extension by zero commutes with multiplication, so the covariance law is preserved. `scaled` retains the measures and uses `ofFactors` to supply convergence and rational representatives.

For `matches_scaled`, independence of representatives allows the same transversal on both sides. The stable orbital integral is linear in the test. Expanding `Factors.row_apply` shows that a common scalar multiplies the whole transfer row, including when its support is empty. Hence testing against the scaled factors is equivalent to testing against the original factors with the inverse scalar on the connected test.

`Transfers.UsesMatchingData.row` applies the formula to the unit given by the correction. The orbit charts are unchanged. This identifies the matching relation in row coordinates and makes no change to the Whittaker normalization in the original point coordinates.
