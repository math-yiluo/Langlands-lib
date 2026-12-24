# Retaining a condition on the selected source of the mixed member with component-tempered input

`MixedComponentAuxiliary.FamilyOfSource` joins the choice of member and the parameter comparison of AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §7.6, pp. 132–137. It is a derived statement about case (4c).

Take the smaller presentations from `MixedKeys.Pair`, counts on the first one and a selection system `MixedComponentSelect.FamilyInput`. For a predicate $Q$ on the selection and its `MixedMember.Input`, assume that every inducing parameter with the prescribed trace admits a selection and input with the given dimensions, Weil representations and parameter, satisfying $Q$. For example, $Q$ may specify the coordinates of an ordered product. This statement leaves construction of that selection to the source argument.

On the parameter side take a cuspidal label and `JacquetBasisA` on its line. Require its dimensions and Weil representations to agree with the given family. The two trace hypotheses identify that family on the original blocks and on all catalog blocks over the original lines at the new inducing key. The theorem takes as lemmas the inducing parameter and tensor model statements, cancellation for direct sums, and the original shape and tensor statements.

The conclusion gives a selected occurrence, its input satisfying $Q$, and a summand above it with marked data and the operator of the actual one-block induction. The factors and the marked multisegment agree with the selected input. The residual member, its generator, the ordinary tempered key and occurrence, and the marked cuspidal label are preserved. For every diagram with the given paired map the assertion `StarAt` holds. The factor expansion for the two sets of data has a mixed block simultaneously conjugate to
$$
\rho_1\boxtimes S_{d-1}\boxtimes S_2 .
$$
Here $\rho_1$ is the selected Weil representation. This identification supplies the hatted block for the normalization comparison. The comparison of operators and the realization of the diagram are separate steps.

The selection uses `MixedComponentSelect.FamilyInput`. Its temperedness test is confined to the residual group and the groups of standard degree greater than two. The calculation uses the selected occurrences with that degree restriction.
