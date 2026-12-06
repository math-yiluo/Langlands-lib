# Injectivity on relative cohomology by restriction to arithmetic charts

`harrisAutomorphicChartRestrictionIntertwiner` takes fixed-level automorphic forms of a positive
real scalar character to the family of smooth functions on the normalized unitary quotients.
Right translation intertwines the compact actions. The inverse real tangent chart lifts real
unitary directions to the multiplier kernel, where restriction commutes with right derivatives.
Every complex unitary Lie element is a complex linear combination of real directions, which gives
the compatibility with the complexified action.

`HarrisAutomorphicChartCohomologyInjectivityStatement` asserts that for a division algebra, chart
restriction tensored with a split intertwining inclusion of finite-dimensional coefficients is
injective on relative unitary cohomology in every degree. Arbitrary compact open finite levels,
positive real scalar characters, and Harris charts are allowed.

`harrisAutomorphicChartRestriction_cohomologyMap_injective` applies
`cohomologyMap_injective_of_central_finiteKernels` to this restriction with a split intertwining
inclusion of finite-dimensional coefficients. The automorphic forms are compact-finite, so their
restrictions lie in the compact-finite part of the target family. For the division algebra the
chart index is finite and each lattice quotient is compact. The sum of the quotient Haar pairings
is definite and supplies the adjoints required by the retraction theorem. On automorphic forms the
adapted square sum has finite-dimensional monic polynomial kernels and is locally finite. Its
difference from twice the compact square sum commutes with the unitary Lie algebra. These
properties give injectivity in every degree.

This is the compact-chart application of the relative-cohomology retraction implemented in
`HarrisTaylorCMMatsushimaInjectivity`. The component and tangent inputs come from
`HarrisCompactArithmeticComponents`, `HarrisAutomorphicChartRestriction`, and
`HarrisNormOneRealLieChart`. The compact-finite Haar pairing is that of
`HarrisUnitaryFiniteSmoothFamily`, and the square-sum properties are proved in
`HarrisAutomorphicInvariantComplements`.
