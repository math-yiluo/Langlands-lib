# Banach-valued continuation of weighted archimedean charts

`kpWeightedChartIntegralSMul` integrates a complex Banach-valued amplitude
against the real and complex rank-one weights of `KPWeightedRootCharts`.
When every weight parameter has positive real part, a continuous amplitude
is bounded on the product of the compact chart rectangles. The product of
the absolute weights is integrable there. In this chamber, continuous linear
scalar tests commute with the integral.

`exists_differentiableOn_cleared_kpWeightedChartIntegral` assumes entire
weight parameters, a jointly real-smooth amplitude, and holomorphy in the
spectral variable on a ball. It constructs a holomorphic Banach-valued
numerator on that ball. On an open nonempty convergence patch inside the
ball, the numerator equals the integral multiplied by an entire scalar
factor that is nonzero on the patch.

The proof applies `CompactJetParameterContinuation` to the product of the
cotangent and polar Mellin continuations from `RankOneJetIntegralContinuations`.
Compactness of the closed parameter ball bounds the real parts of the
effective Mellin exponents. The real charts use the given exponents and the
complex charts use twice those exponents. Taylor subtraction in each chart
gives finitely many denominator factors. Their product is the scalar
multiplier. Smooth cutoffs supported in compact sets restrict the amplitude
in the chart and parameter variables. The cutoffs equal one on the chart
rectangles and the closed parameter ball, so they preserve the convergent
integral. The integral is invariant under reindexing the finite dependent
product by the corresponding measure-preserving equivalence.
