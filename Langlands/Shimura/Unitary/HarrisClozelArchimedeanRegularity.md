# Regularity of the archimedean tests

`HarrisClozelArchimedeanTests.twistedTest` selects the distinguished twisted
function at the distinguished index and the corresponding definite twisted
function elsewhere. `isRealChartTest_twistedTest` verifies the chart criterion
of `HarrisClozelChartTest` at each index using the matrix smoothness in the
respective test pair.

For a finite-dimensional coefficient space, `isRealChartTest_unitaryTest`
verifies the same criterion for the assembled unitary test. Given a continuous
homomorphism from an infinite adelic reductive group, compose with the inverse
product equivalence and project to each factor. The distinguished function is
smooth on plots by the matrix criterion. On the compact complement,
`continuous_complementMatrixCoefficient` gives the continuity needed by
`isRealChartTest_character` for the whole complementary representation. The
product formula for `harrisUnitaryCoefficientProductTest` then gives the
pullback as the product of those two smooth functions times a constant from
the compact Haar normalization. Compact support and continuity come from the
bundled test.

## Origin

These are consequences of the test pairs and product construction in
`HarrisClozelArchimedeanTests` and the smoothness criteria in
`HarrisClozelChartTest`. They allow the same unitary function used in the
archimedean cohomology argument to be used in an adelic test.
