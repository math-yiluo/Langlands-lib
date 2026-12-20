# Jacquet inputs for scalar induction on the co-tempered rows

`StarBranchesStatement` combines the initial and derivative calculations in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, §§7.2–7.6. It is a derived
implication for a fixed local system and an assigned Aubert family.

`starScope` restricts the domain of the marked induction to co-tempered
ambient keys for the given group or for groups of strictly smaller degree.
Assume the inducing keys are co-tempered and the block characters are
linearly independent at every key. `StarRowInputs` gives the parabolics,
Jacquet table with its previous derivative rule, and the comparison of
swapped blocks and their middle weights with the assigned Aubert row.
Only the tempered occurrence identified with this row, its duality, group
and representation is used for `StarBranchInputs`.

For an almost supercuspidal inducing representation the latter data give
`InitialTableInputs` and `InitialOrdinaryRow` on the same Jacquet table.
The additional row `InitialSameTable` is needed only for a distinguished
block of the same type. In all other cases the inputs give the first
derivative realization and the appropriate lift in each of cases (a), (b)
and (c), with its stated parameter and occurrence conditions.

Under `StarStepsStatement`, `StarPacketInitialStatement`, `StarShapeStatement`,
`DirectSumLStatement`, the Jacquet rules and the step lemmas, these data
give `StarPacketSteps` on that domain. In particular, the initial scalar
equation is a conclusion of the initial calculation.
