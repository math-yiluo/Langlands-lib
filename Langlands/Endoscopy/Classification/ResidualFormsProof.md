# Proof of the residual criterion using positive forms

`Langlands.Endoscopy.Classification.residualForms` proves [`ResidualFormsStatement`](ResidualForms.md).

For an individual proper presentation, `gl_smaller` verifies the degree bounds on all the general linear blocks. `of_towerStrings` and `lateSpeh` give their positive forms. The residual key is strictly smaller, so `smaller_unitary` projects the unitary stage for its packet from `Below`. Apply `inductionPreservesForms` with the specified normalization. The result covers every supported residual class independently of the target labels.

For each non-self-dual one-pair presentation in `ResidualInductionFormula`, use these forms with `InductionTrace.unmarked_of_unitary`. Admissibility gives semisimplicity for a unitarizable representation. Finite generation and the character calculation give the splitting with the specified multiplicities. Retaining the transfer tests and determinant actions gives `ResidualTransfer`.

`residualInput_of_transfer` inserts the determinant compatibility and the hypotheses on removal and normalization. `normalizedInductionOfSmaller` uses the smaller packet relations and all current relations to recover the assigned decomposition in the proper non-tempered case. A second use of `lateSpeh` gives positive induction for that decomposition. `component_unitary_of_induction` restricts the positive forms along the summand embeddings to reach all occurrences.
