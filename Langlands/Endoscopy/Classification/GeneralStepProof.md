# Proof of the general parameter implication

`generalStep` proves [GeneralStepStatement](GeneralStep.md) with the stated comparison hypotheses.

## Opposite component and determinant action

For an even orthogonal target, positive degree gives index two. Multiplication stays in the identity subgroup exactly when both operands have the same component. Thus the sign of the component is a character. [Residual spectrum](../Tempered/ResidualSpectrumProof.md) gives its twist on actual admissible models and the splitting of any test into the two components.

Twist the label of every occurrence and multiply its pairing by the parity character of the descended determinant. For a test on component $d$, the new distribution at $s$ is the old one times the parity character at $\det(s)+d$. The Arthur element does not change the determinant. The multiplier is one on the prescribed component. On the other component the original distribution vanishes by the identification with the proposed values and the vanishing hypothesis. Add back the two parts of an arbitrary test. [Determination by distributions](PacketDeterminationProof.md) now gives the permutation implementing the determinant action, with both label and character equations. This argument only claims a permutation satisfying those equations.

## Intertwining and independence

Apply the ordered test hypothesis to the finite tensor sum supplied for a word. Its value is also the actual intertwining trace, so the two functions agree on supported tests. To extend the equality, use the [component model](ComponentInductionProof.md) obtained from descent and the unmarked lists. A marking exists and its distribution is the action trace. At the representative $s_z+s_\psi$ the two copies of $s_\psi$ cancel, so the model equation identifies this distribution with the trace of the self-intertwiner. This proves additivity under component splitting for the latter without assuming compatibility with the assigned packet. The vanishing hypotheses then remove both opposite-component values. For a connected target the support requirement is automatic.

The principal test gives ECR1. The tensor sum of length one gives ECR2. Use `inductionByComponents` with the all-test word comparison to recover compatibility and ALIR. For independence, apply the all-test comparison to both packets at the same words of the whole-group presentation. Every class of $s+s_\psi$ is represented by such a word. This equates all distributions and hence the two packets with their joint multiplicities. There is no change of the chosen endoscopic datum in the supported calculation.

## The degree step

For an isolated row use `Isolation.distribution` and transport it along the assigned occurrence equivalence. For the other rows use pair removal, strict descent and the supplied smaller packet relations. Mark the component action of the normalized model, use the assignment to identify its distribution, and recover the normalized decomposition by `inductionByComponents`. The parameter presentation comes from `LocalSystem.presents`. Each character takes values in the two signs by exponent two. Together with the preceding comparisons these give `MixedRow.relations`.

`MixedInput.allParameters` uses the tempered case first, then the co-tempered case, then the mixed row. `generalFor` extracts only the smaller packet relations from the smaller conclusions and only the relations from the tempered output. This works for any choice of the tempered membership test. The mixed plane uses its two nontrivial actions to invoke the mixed branch directly. Filling the general field and retaining the other steps gives `Steps`. Apply [staged induction](StagedInduction.md) with `standardDescent` to finish.
