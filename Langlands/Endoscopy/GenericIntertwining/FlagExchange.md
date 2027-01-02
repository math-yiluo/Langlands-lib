# Compact orbit volumes and invariant quotient measures

`LeviParabolic.HasFlagExchange hK P Q` asks that each element of either
radical lie in a compact open subgroup of that radical, and that
`ExchangeVolumes` hold for the two measures `FlagLiftProducts.volumes`
at some choice of nonzero compact orbit masses. A single function `m`
on ordered pairs supplies those masses. For example, the constant
function with value one normalizes both compact orbits to mass one.

This condition connects the geometry in `CoTempered.FlagWallExchange`
to `HasRadicalExchange` for measures given separately from the flag
construction. It asserts no existence of the geometric exchange itself
for a particular classical group.

Assume that the ambient group is second countable. The theorem
`exists_pos_scale_of_covered` compares two nonzero, right invariant
measures finite on compact sets on
\((N_P\cap N_Q)\backslash N_Q\). The stabilizer is closed, since
the Weyl element here is the identity and \(N_P\) is closed.
The compact open cover of \(N_Q\) gives unimodularity of the stabilizer
by `compactOpenCoverUnimodularity`. The open quotient map gives second
countability of the quotient. Thus the uniqueness theorem
`exists_pos_smul_eq_of_rightInvariant_quotient` applies.

For each orientation, `regularPair` verifies the measure hypotheses
for the chosen flag volume. Applying uniqueness twice gives
`HasFlagExchange.exists_scaled`. For any quotient measures \(\xi,\xi'\)
satisfying `QuotientProperties`, there are positive factors \(a,b\)
such that `HasRadicalExchange` holds for \(a\xi,b\xi'\). After rewriting
these two measures as the flag volumes, the same exchange data give
the conclusion. No relation between the two factors is needed.
