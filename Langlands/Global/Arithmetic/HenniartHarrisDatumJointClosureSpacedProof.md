# Realization of a spaced datum with exact stabilizer over a joint closure

`Langlands.Global.harrisDatumCharacterRealizationJointClosureSpaced` proves
[`HarrisDatumCharacterRealizationJointClosureSpacedStatement`](HenniartHarrisDatumJointClosureSpacedStatement.md)
at independent universe levels `uF`, `uE`, `uE'` and `uL`.

The proof takes `χs₀` from `exists_exactWeilStabilizerOver_of_unitAgreement`.
With the normalized reciprocity family in the statement, any auxiliary
character that agrees with `χs₀` on norm-one units has the exact Weil
stabilizer over the joint closure. Its restriction to the Galois closure of
\(F'\) has the ordinary exact stabilizer by
`HasExactWeilStabilizerOver.hasExactWeilStabilizer`.

The ordinary stabilizer implication is the hypothesis of
[`exists_exactStabilizerSpacedDatum_of_unitAgreement`](HenniartHarrisDatumExactStabilizerSpacedProof.md).
This constructs the datum with the original spacing and the prescribed
unit character at `P.v'`. Its conclusion retains agreement with `χs₀` at
the auxiliary place, so the proof applies the same local implication again
to obtain the stronger exact stabilizer for the realized auxiliary component.
