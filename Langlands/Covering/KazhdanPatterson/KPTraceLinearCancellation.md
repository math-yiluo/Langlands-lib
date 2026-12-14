# Cancellation on exceptional scalar orbits

`kpTraceRegularPart` restricts a rational class function to classes of roots of regular elliptic powers, extending by zero elsewhere. A scalar multiple of such a root is again a root of a regular elliptic power, since taking powers introduces a scalar factor. Thus on each retained scalar orbit the scalar sum is unchanged.

`kpTraceRegularPart_tsum` assumes the original summable series is supported on regular elliptic classes and that the full scalar sum at each regular elliptic matrix whose power fails to be regular elliptic vanishes. It regroups the series by scalar orbits. On any discarded orbit with a nonzero term one can choose a regular elliptic representative. The scalar sum equals the sum over that orbit times the cardinality of its stabilizer, which is finite and positive in positive rank. Hence the discarded orbit contributes zero.

`kpTrace_geometric_sum_of_cancellation` applies `kpTrace_geometric_sum_of_scalar_sums` to this restriction. This form of the comparison allows cancellation within an exceptional orbit. It still requires a proof of vanishing of the full scalar sum there.
