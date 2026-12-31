# Positive ordinary trace weights

`IsKPPositiveWeight z` means that $z$ is a strictly positive real number
viewed in $\mathbb C$. It is preserved by multiplication, inversion,
finite products and `finprod`. In the last case the default value on
infinite multiplicative support is one.

`kpSplitActionScale_positive` tracks the sign in the scale formula of
`KPFixedCentreSplitAction`. With the cutoff evaluated at its own character,
its scalar is the volume of the central quotient by the discrete subgroup.
This volume and the Haar comparison factor are positive. The third factor
is the inverse of the input normalization, assumed strictly positive.

`kpTraceLinearDistributionScale_positive` applies the split formula to
the ordinary compression. The factor from `kpLinearNormalization` is
positive by `kpLinearFactors_commonScale`. Each selected multiplier is
positive by hypothesis. The other multipliers are positive central unit
scales by compactness and openness of the integral subgroups. The remaining
finite product compares Haar measures on the selected local groups.

`exists_positiveKPTraceLinearWeight` retains this sign in the construction
of `KPTraceLinearWeight`. Use the distribution scale of a zero reference
test with the fixed central measure. For each tensor,
`kpTraceLinearDistributionScale_congr` identifies its scale with this one,
so `kpTraceLinearOperator.distribution` gives the required equality with
a single strictly positive weight for all the tests.
