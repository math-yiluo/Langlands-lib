# The normalized determinant split on the linear side

`kpTraceLinearSplitScale` is the scalar converting the normalized split integral to the canonical adelic integral for $\mathrm{GL}_{r+1}$. Push the product of the positive real Haar measure and the transported norm-one Haar measure through the inverse of the adelic determinant coordinates. Take its Haar scalar relative to the group scheme Haar measure and multiply by the inverse of the tensor normalization $c$.

`kpTraceLinearSlices.splitOperator` assumes that the matrix test pulls back to an adelic test function with vanishing constant terms on every two-sided slice at a single finite place. The normalized split test then integrates to the canonical operator multiplied by `kpTraceLinearSplitScale`. This operator is trace class and has cuspidal image.

The identity follows by pulling the scalar out of both integrals and applying `kpTraceSplitAverage_integral` to the composite coordinates. The representation on the second coordinate agrees with the full action by `kpTraceLinearAction.split`. Trace class and cuspidality follow by scalar multiplication from `kpTraceLinearSlices.traceClass`.
