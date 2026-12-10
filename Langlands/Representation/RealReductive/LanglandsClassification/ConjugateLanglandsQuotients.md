# Quotients of compact-conjugate Langlands data

`ConjugateLanglandsQuotientsStatement` gives one implication of
Langlands quotient disjointness for real reductive groups of inner
type. If two sets of Langlands data are conjugate by \(K\), then their
irreducible Langlands quotients are equivalent. The statement assumes
`InductionBasicStatement`, `TemperedOppositeIntertwiningStatement`,
and `TemperedOppositeCoefficientLimitStatement` for the fixed-datum
uniqueness argument.

Borel and Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups* (2nd ed., 2000), IV.4.6, give
uniqueness of the irreducible quotient for a fixed datum. The resulting
comparison for conjugate data is the implication complementary to the
standard-datum uniqueness in IV.4.9.

The proof uses `langlandsQuotientConjugation` to transport the second
quotient map to the first datum. The theorem
`langlandsQuotientUniqueFromInputs` then supplies equivalences from both
quotients to the same module. Composing the first equivalence with the
inverse of the second gives a linear equivalence. Applying the second
equivalence verifies that this composition intertwines the compact
and Lie algebra actions.
