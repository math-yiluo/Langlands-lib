# Local comparison of witnessed cyclic associations

`exists_witnessedGenerators_cyclicComparisonTC` starts with one weakly associated
Weil and cuspidal pair and a finite direct sum of individually associated
constituents over a cyclic extension. The supplied isobaric datum is their weak
base change, with the constituent multiplicities retained.

The local-to-relative Weil tower premise supplies an upper local map and a
square commuting up to conjugation. `continuousRestrict_localExactClass_eq_sum`
then identifies restriction with the sum of the upper local exact classes.
`continuousRestrict_completionWeilTransport_square` transports this identity
to the given p-adic embedding. [Exact completion square](../CompletionWeilExactSquare.md)

Henniart's Théorème 2.4 provides normalized induction factors of the
local components through the totally complex associated induction premise.
The theorem uses the attached supports of these same witnesses to
assemble the upper support multiset. For the lower datum, the unitary
central-character comparison gives unitarizability of the cuspidal class.
`IsobaricData.cyclicBaseChangeLatticeMap_localSupport` applies the nonsplit
support clause of Arthur–Clozel III.5.1 to the two unitary isobaric data.
It identifies the base change of the lower support element with the sum
of the upper elements on the full integral supercuspidal lattices.
[Attached local support](HenniartWitnessedLocalSupportTC.md)
[Cyclic base change on support lattices](../../Automorphic/Unramified/CyclicBaseChangeLocalSupportComparison.md)
