# Level kernels on the real unit chart

`IsPlaneChartKernelLimit` restricts the compact tests of `IsPlaneKernelLimit`
to those whose closed support lies where the first coordinate of the real
hyperbolic pair is invertible. The same approximate identity must work for
every such test.

`IsNormalizedPlaneFamily.chartKernelLimit` proves this property for the
sum over rational levels of the products of the real and finite measures,
with any constant real weight $m\ge 0$. The multiplier on the kernel side
is the complex image of $m$. The diagonal coefficients are fixed by the
involution, and the algebra is simple. The real block, skew and unit
measures are Haar measures as in `IsNormalizedPlaneFamily`.

The argument extends the row density calculation in `HermitianFrameCoarea`.
The real chart has compact inverse image on the projected support, so
`HasContinuousFiberDensity.chart` combines real integration in the free
variables with the given finite disintegration. Transport by `joinRow`
produces a continuous compactly supported density. At a rational row the
chart specializes to `realPlaneChart`, which identifies the density there
with the required product integral. The same compactness argument proves
`integrable_realPlaneMeasure_prod` separately on each rational fiber.
Finally `HasRowTestDensity.tendsto_sum` uses the densities for both the
test and its norm to justify summation and the limit. The argument leaves
the Haar normalization of the diagonal block independent of that of the
two hyperbolic coordinates.
