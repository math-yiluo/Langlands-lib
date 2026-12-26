# From a common catalogue to positive induction

`Langlands.Endoscopy.Classification.chartInduction` proves [`ChartInductionStatement`](ChartInduction.md).

Read off the general linear strings from `InductionCatalog`. Compose the Weil maps with the equivalence onto the Weil subgroup of the trivial extension of the coefficient field. Continuity of the inverse allows `semisimpleParameters_of_weil` to apply complete reducibility. [TensorRangeProof](TensorRangeProof.md) now gives the standard range and removal of a pair, including the dual dimension equality used in determinant twisting.

Van Dantzig's theorem gives the nonarchimedean group instance from the topology of the target. On presentations the unimodularity conditions and `normalized_of_coordinates` give the required normalization of the chosen model. On the other one-pair inductions, use `ResidualChart.formula` with packet determination, the endpoint, dual dimension equality, ordinary induction trace formula and unimodularity. This gives the determinant actions and the same matrix for the trace and transfer tests.

Apply [ResidualFormsProof](ResidualFormsProof.md) using the strings and the smaller conclusions. The residual input follows before invoking the current relations. The final implication uses those relations for the given assignment, with the two restrictions on the parameter, to give the positive decomposition and occurrence-wise positive forms.
