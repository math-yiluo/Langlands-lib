# Polynomial approximants on the compact-finite real standard module

`realStandardProfileApproximation` proves `RealStandardProfileApproximationStatement`.
For every positive rank and positive integer scale `t`, it supplies a complex
linear endomorphism `A` of the compact-finite real standard module. Its compact
profile has degree at most `t^4` on every input. It preserves each fixed degree
layer and commutes with the derivatives along a finite set of skew matrices.
The compact profile of `A v - v` has supremum norm at most `C/t` times the sum of
the profile norm and the profile norms of these first derivatives. The set and
constant depend only on the rank.

The polynomial kernel from `orthogonalNormalizedPeaks` acts through
`RealStandardCompactAverage.averageMap`, with the group translate equal to the
identity. Its restriction is left convolution on continuous profiles. The two
degree properties follow from convolution. Right translation commutes with left
convolution. Apply scalar compact compatibility to orthogonal exponential
curves and use uniqueness of their derivatives to obtain the commutation with
the skew directions. The first-derivative Lipschitz estimate and the first
moment of the normalized peak give the approximation error.
