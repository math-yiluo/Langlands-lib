# Relative cohomology of chart restrictions at arbitrary normalized points

Module `Langlands.Shimura.Unitary.HarrisAutomorphicChartPointCohomology`.

This module extends the injectivity theorem of `HarrisAutomorphicChartCohomology`
from the chosen double-coset representatives to any family of representatives,
using the restrictions of `HarrisAutomorphicChartPointRestriction`.

`harrisAutomorphicChartRestrictionAt_lie` shows that restriction at a normalized
adelic point commutes with the complexified unitary Lie action. The inverse real
tangent chart lifts real unitary directions to the multiplier kernel, where
restriction commutes with right derivatives. Every complex unitary Lie element is a
complex linear combination of real directions.
`harrisAutomorphicChartRestrictionAtIntertwiner` is the resulting intertwiner of
the unitary relative pair into smooth functions on one unitary quotient.
Compatibility with the compact action is right translation.
`harrisAutomorphicChartFamilyRestrictionIntertwiner` combines these maps for a
family of points. `harrisAutomorphicChartRestrictionIntertwiner_eq_family` identifies
it at the chosen representatives with `harrisAutomorphicChartRestrictionIntertwiner`.

`HarrisAutomorphicChartFamilyCohomologyInjectivityStatement` concerns a family of points
in which each point represents its indexed double coset. It asserts that for a division
algebra, the family restriction tensored with a split intertwining inclusion of
finite-dimensional coefficients is injective on relative unitary cohomology in every
degree. Arbitrary compact open finite levels, positive real scalar characters and Harris
charts are allowed.

`harrisAutomorphicChartFamilyRestriction_cohomologyMap_injective` applies
`cohomologyMap_injective_of_central_finiteKernels`. The automorphic forms are
compact-finite, so their restrictions lie in the compact-finite part of the target
family. For a division algebra the chart index is finite and each lattice quotient is
compact. The sum of the quotient Haar pairings is definite and supplies the adjoints
required by the retraction theorem. On automorphic forms the adapted square sum has
finite-dimensional monic polynomial kernels and is locally finite. Its difference
from twice the compact square sum commutes with the unitary Lie algebra. The family
restriction is injective by `harrisAutomorphicChartFamilyRestriction_injective`.

The component and tangent inputs come from `HarrisCompactArithmeticComponents`,
`HarrisAutomorphicChartPointRestriction` and `HarrisNormOneRealLieChart`. The Lie
compatibility identifies the differential on smooth quotient functions with the
smooth Lie action through `harrisUnitarySmoothDifferential_eq_lieAction`. The
compact-finite Haar pairing is that of `HarrisUnitaryFiniteSmoothFamily`, and the
square-sum properties are proved in `HarrisAutomorphicInvariantComplements`.
