# Ordinary class weight for realized twists

Fix a trace cover, components at a finite set $V$ of finite places, positive
linear multipliers $a_v$, a nonzero split normalization and a reference
central test on the norm-one group. Use the reference measure and cutoff
for all varying tests. For the local trace place $A_v$ of each component,
use its linear Haar measure $\mu_v$, obtained by matching a sheet of the
cover. Write $D$ for `kpTraceLinearDistributionScale` with these data and
$R=D/\prod_{v\in V} A_v.\mathrm{factor}$.

Under the stated topology and measure hypotheses,
`KPTraceCoverData.RealizedLinearWeightStatement` asserts $R\ne 0$ and gives
the following formula for an ordinary cuspidal index $S$ with the given
central character, fixed vectors outside $V$ and `RealizedTwist` models
$s_v$ at $V$.

$$
\operatorname{linearClassWeight}(P,[S]) = R
\left(\prod_{v\in V} A_v.\mathrm{twistedLinear}(s_v,x_v)\right)
\operatorname{Tr}(\operatorname{kpLinearInfiniteOperator}(S,g)).
$$

Here the tensor factors satisfy `kpTraceTensorFactors` and `TameOutside`,
the linear tensor has `kpTraceLinearRegularity`, its prescribed factors are
`selectedLinear` for the tests $x_v$, and its infinite product is the smooth
compact kernel $g$. The operator $P$ represents the linear adelic test with
the specified central cutoff average.

The proof `realizedLinearWeight` uses `kpTraceTransferFactor_ne_zero` and
`kpTraceLinearDistributionScale_ne_zero` for nonvanishing. It constructs the
central test from the varying tensor and the cuspidal character, retaining
the reference measure and cutoff. The local components required by
`kpTraceLinearOperator.distribution` come from `RealizedTwist` in the
coordinates of `kpTraceCompletion`. The scale agrees with the reference
scale by `kpTraceLinearDistributionScale_congr`. Expanding `twistedLinear`
and cancelling the product of transfer factors yields the formula.
