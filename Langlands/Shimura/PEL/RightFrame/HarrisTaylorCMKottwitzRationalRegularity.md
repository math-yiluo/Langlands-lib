# Regularity of rational points in the real and finite charts

`RationalRegularityInChartsStatement` transfers rational regularity in a
central simple unitary datum to the matrix charts. When the reduced
characteristic polynomial of a rational similitude is separable, its
real image has distinct roots in every Harris real matrix chart. Its
image at a rational prime has separable characteristic polynomial in
every component of the geometric finite chart.

The proof `rationalRegularityInCharts` identifies each real matrix
characteristic polynomial with the reduced polynomial mapped along the
CM embedding of that chart. It uses
`reducedCharpoly_eq_of_centerCompatibleChart` and the real tensor
decomposition on the rational point, then applies
`Polynomial.nodup_roots` to the extended separable polynomial.

For the finite chart, the place tensor decomposition expresses the
local coordinate as the image of \(1\otimes a\), where \(a\) is the
underlying rational algebra element. The matrix chart over the
completion, reindexed to the reduced degree, computes the coefficient
extension of the reduced characteristic polynomial.
`pointMatrices_baseGeometricPoints` identifies the geometric coordinate
as the further extension of this matrix along the prescribed completion
embedding. Separability is preserved by both field maps.

These are the regularity conditions used in the real orbital values
and in the local regular stable matching for the Harris comparison.
