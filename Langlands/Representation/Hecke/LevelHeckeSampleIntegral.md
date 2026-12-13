# Comparison of level samples with Haar integration

The pairing `levelPairing` integrates the product of a test with the
normalized corner function of a level Hecke element. For a two-sided Haar
measure and a locally constant test, `eventually_levelPairing_eq_sample`
identifies this pairing with every sufficiently fine sample at the identity.

For one coset $gK$, the normalized indicator has integral one. Translate the
test on the right by representatives of $K/J$. Each term gives the same
integral against the normalized indicator by right invariance of the measure
and of the coset. If the test is right $J$-invariant on $gK$, the sum of
these translates is constant there because multiplying the representatives
on the left by an element of $K$ permutes the cosets modulo $J$. Dividing by
the number of cosets gives exactly `cosetSample`. Compactness and local
constancy supply the required invariance simultaneously on the finite support
once the subgroups shrink sufficiently. The expansion in `LevelHeckeCornerLinear`
then gives the comparison by linearity.

`MatrixSeparation.integral_eq_zero` applies `LevelHeckeCutoffTrace` to this
comparison. Under its matrix separation, trace vanishing, second countability
and normal subgroup hypotheses, the integral against each locally constant
integer-valued test admitting class power lifts is zero.
