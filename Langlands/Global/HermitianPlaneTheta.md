# Fourier invariance of the extended Hermitian theta discrepancy

For an adelic Hermitian space formed by adding a hyperbolic plane to a
diagonal block, `planeThetaDiscrepancy` subtracts the phase integral series
multiplied by the ambient quotient mass from the integral against the
punctured theta measure. Both terms omit the point evaluation at zero.

`planeBoxMeasure` projects a measure onto the real factor after restricting
its finite coordinate to a given set. If this projection has temperate
growth for every compact additive subgroup, `integrable_plane_of_growth`
gives integrability of each `IsPlaneRowTest`. Indeed, the finite support
bound from `HermitianPlaneSummability` puts the support in a box determined
by a compact subgroup in each coordinate. Compactness follows from the
product description of `planeDisplacements`. For an integrable inverse
power of $1+\|x\|$ on the projection, `exists_plane_real_bound` gives the
corresponding pointwise bound on the test, using
$1+\|x\|\le 2\max(1,\|x\|)$.

Suppose the algebra is simple, the diagonal entries are symmetric units,
and the punctured theta measure is finite on compact sets.
`planeIsometryDomain_finite_of_theta` gives a finite averaging measure.
In each box, the closed real ball of radius two times the compact subgroup
has finite mass. Since the group action respects subtraction,
`thetaBoxMeasure_hasTemperateGrowth` yields the required growth bound.

For a row Schwartz–Bruhat test whose translates by the isometries are also
row Schwartz–Bruhat, `planeThetaDiscrepancy_fourier` applies
`integral_puncturedThetaMeasure_sub_series_fourier`. The two inputs are
Poisson summation on each translate and the Fourier identity for the full
quadratic phase series. The action preserves the pairing and the normalized
additive Haar measure, and the transform is a row test in the dual basis.
`planeThetaDiscrepancy_compactOpen` specializes this result to a real
Schwartz function times a finite compact open indicator, using
`compactOpenPlaneTest_action` to check every translate.
