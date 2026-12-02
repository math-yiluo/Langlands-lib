# Spaced Harris datum with exact Weil stabilizer over a joint closure

`Langlands.Global.HarrisDatumCharacterRealizationJointClosureSpacedStatement`
has the four independent universe levels of
[`HarrisDatumCharacterRealizationExactStabilizerSpacedStatement`](HenniartHarrisDatumExactStabilizerSpacedStatement.md).
It takes a finite extension \(T/F\) in the same common algebraic closure as
\(F'\) and retains the hypotheses of that statement. It supplies the spaced
exact-stabilizer datum and the prescribed unit character at `P.v'`, together
with `HasExactWeilStabilizerOver F F' T (weilCharacter F e F' χs)`.
This says that the restriction of the auxiliary Weil character to the Weil
group of the Galois closure of \(F'T/F\) has stabilizer exactly \(W_{F'}\)
in \(W_F\).

Harris's construction uses the corresponding condition over the Galois closure
of \(F'/F\) (Harris 1998, proof of Lemma 4.7, (4.12), printed p. 204,
`harris-1998-local-langlands`). The stronger formulation uses the same local
unit-character prescription with the larger Galois closure. Agreement on
norm-one units controls the unit-norm stabilizer over that closure, as in
[`JointClosureExactStabilizer`](JointClosureExactStabilizer.md). The prescription
of the unit components follows Henniart 2000, §3.4, condition 3), p. 449, and
§3.6, Lemme 3, p. 451 (`henniart-2000-simple-proof`). The Library's spaced
realization chooses weights with gaps of at least two, as explained in the
paired spaced statement.
