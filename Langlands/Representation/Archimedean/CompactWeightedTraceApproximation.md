# Compact weighted approximation of trace pairings

`HasUnitMassChartTail` means that continuous weights on a compact subgroup
are nonnegative real valued with unit mass and are bounded by \(D/(n+1)\)
outside an identity chart ball of radius \(r/(n+1)\), with \(D\) nonnegative.
For a probability measure on the subgroup,
`tendsto_integral_smul_of_chartTail` shows that such weighted averages of
a continuous vector-valued function converge to its value at the identity.

The proof uses the inverse chart to put a sufficiently small chart ball
inside a neighborhood on which the function differs from its value at the
identity by less than half the desired error. The integral of the norm of
the difference is bounded using unit mass on that ball and the uniform
bound on the continuous function on the compact subgroup outside it.

`operatorTrace_compactWeightedOrbit_tendsto` applies the integral estimate
to each orbit map of a continuous Hilbert action. Uniform boundedness bounds
the resulting sequence of averaging operators in operator norm. Strong
continuity of the trace pairing with a fixed trace-class operator then
gives convergence of the traces.
