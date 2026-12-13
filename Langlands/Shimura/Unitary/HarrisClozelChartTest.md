# Real chart tests

`IsRealChartTest` requires a continuous compactly supported function on a
group with a topology to pull back to a plot-smooth function along every
continuous homomorphism from the infinite adelic point group of a connected
reductive affine group locally of finite type over a number field. This
criterion applies to a single factor via `IsRealChartTest.of_chart` and to
a finite product via `isArchimedeanTestAt_chartProduct`. In each case the
chart is a topological group isomorphism at a single infinite place and
the conclusion is `IsArchimedeanTestAt` there.

## Origin and proof

The two kinds of tests come from `ClozelRealPlace.NoncompactPlacePair` and
`ClozelRealPlace.CompactPlacePair`. In `isRealChartTest_of_unitHom`, compose
the homomorphism on the infinite points with a continuous homomorphism to
the units of a finite-dimensional real Banach algebra. This composition is
smooth by `finiteDimensionalUnitHomSmooth` for the reductive Lie group
structure. Compose with the inclusion into the algebra and a smooth scalar
function, then apply `reductive_isPlotSmooth_iff_contMDiff`.

* `isRealChartTest_of_matrix` takes the complex matrix algebra in the
  one-factor Harris model. The entries in `ClozelRealPlace.IsTestFunction`
  are a real linear function of an algebra element.
* `isRealChartTest_character` assumes a compact group and a finite-dimensional
  complex representation with continuous matrix coefficients. Express it
  in a basis as a continuous homomorphism to invertible matrices. Matrix
  trace divided by a fixed scalar is smooth on the ambient algebra, and
  the domain is compact.

For a product chart, each projected homomorphism therefore gives a smooth
factor along any plot. Multiply these factors and use
`hasCompactSupport_chartProduct` for compact support.
