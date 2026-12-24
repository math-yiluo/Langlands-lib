# Computing the nilradical weights of a standard matrix parabolic

`standardNilradicalWeights` proves the standard endpoint identification for the p-adic split groups of type B and C and quasi-split unitary groups. This is the weight calculation used to compare the normalizations in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, §1.7 and Appendix A.6, proof of Proposition 1.7.2. The archimedean application is separate.

## Dominance criterion

`ArthurNormalization.nilradicalWeights_of_dominant` works in an arbitrary frame. Suppose the standard Levi level is nonnegative on the subgroup in the matrix-entry sense and every split central cocharacter nonnegative there pairs nonnegatively with all positive coroots. A strict positive pairing then excludes the negative coroots. It also gives a nonzero restriction by evaluation on the witnessing cocharacter. Conversely `ClassicalWeight.eval_level_pos` gives strict positivity at the level for every nonzero restriction of a positive coroot, and `ClassicalWeight.level_mem` puts that witness in the split centre.

## The matrix calculation

In each family the negative of the exponent of the level at a matrix index is its block label. Block upper triangularity thus proves the level condition. For each pair of consecutive indices, the elementary matrices in `BC.Transporter.step_raw` or `Unitary.Transporter.step_raw`, applied with constant zero labels, give an upper triangular group element with nonzero entry there. Monotonicity of the actual block labels puts that element in the given parabolic. The entry test implies that the exponents of any admissible cocharacter decrease weakly from each index to the next, hence along the whole ordered index set. The empty case is vacuous.

On the left indices this gives the inequalities for difference coroots. In the nonlinear types comparison with the reversed index gives $y_i\ge -y_i$, hence $y_i\ge 0$. This proves the required inequalities for sums, doubled axes and single axes as well. The standardness hypotheses follow from `BC.geometry` and `Unitary.geometry`.
