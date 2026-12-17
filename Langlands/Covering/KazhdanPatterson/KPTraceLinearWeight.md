# Uniform ordinary trace normalization

`KPTraceLinearWeight` expresses separation of an ordinary class weight as a
fixed complex scalar times the finite distribution evaluated on the selected
tests times the trace of the infinite kernel. The local factors must use the
specified multipliers on the selected set and scaled integral units outside
it. The formula is conditional on regularity, realization of the infinite
kernel, compactness and continuity of the adelic test, and realization of the
cut operator.

`exists_kpTraceLinearWeight` derives this internal formulation from
`kpTraceLinearOperator.distribution`. It uses the given outside fixed vectors
and irreducible admissible local components in the specified completion
coordinates. The distribution is the product of their characters for the
given Haar measures. The rational central character and cutoff give a
`KPTraceCentralTest` for the zero function. Its distribution scale is
nonzero by `kpTraceLinearDistributionScale_ne_zero`, using positivity of the
local multipliers and nonvanishing of the adelic scalar. For each tensor,
`kpTraceLinearDistributionScale_congr` identifies this scale with that of
the actual test, since both use the same central measure. The distribution
formula then gives the claimed equality for every permitted operator.
