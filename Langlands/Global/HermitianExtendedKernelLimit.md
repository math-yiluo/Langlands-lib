# Removing the real unit restriction

`IsNormalizedPlaneFamily.kernelLimit` gives `IsPlaneKernelLimit` for the
sum of the real and finite products over all rational levels with a common
weight $m\ge 0$. It assumes a nonempty diagonal block with invertible
symmetric coefficients, a simple rational algebra in which every nonzero
element is a unit, an involution of the second kind and Haar measures in
the three real chart variables. In particular all continuous compactly
supported tests are integrable for this sum.

The argument extends `HermitianChartKernel` and `HermitianUnitChart`.
`HasPlaneErrorMajorant` bounds the errors of a sequence of approximants
by the real parts of integrable functions tending almost everywhere to
zero for the ambient Haar measure. It requires one integrable majorant in
space and one summable bound for all the phase coefficients. Dominated
convergence for each integral and then for the frequency sum shows the
phase series tends to zero. Applying `tendsto_planeKernelIntegral` with
the absolute kernels proves `HasPlaneErrorMajorant.kernelError`. This
allows `HasVanishingKernelError.extend` to extend the chart limit, using
the chart limit also for the norms of the approximants.

For `IsPlaneChartKernelLimit.extend` the approximants multiply the given
test by `unitCutoff` in the first hyperbolic coordinate. Scalar translation
shows that this coordinate is a unit almost everywhere for the ambient
measure. It is also a unit almost everywhere for the proposed limit, by
hypothesis. The error is dominated using the complementary cutoff on the
product from `exists_planeProductTest_majorant`. The coefficient bound
`norm_planePhaseIntegral_cutoff` gives the required summable domination.
For the normalized sum the chart condition follows from `ae_realPlaneMeasure`
on each summand, and `IsNormalizedPlaneFamily.chartKernelLimit` supplies
the initial convergence.
