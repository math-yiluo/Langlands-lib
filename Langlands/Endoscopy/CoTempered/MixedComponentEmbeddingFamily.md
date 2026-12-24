# Ordered embeddings and maximality on the mixed line with component-tempered input

`MixedComponentEmbeddingFamilyStatement` concerns the two inclusions in AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §7.6, p. 132, and the maximality condition for packing the negative factors. This derived statement works with the selected occurrences and exact Jacquet words of `MixedComponentSelect.FamilySelected`.

For each larger length $e>d$ of the same parity, the one-step Jacquet operators at $(e-1)/2$ on the tempered dual and at $(1-e)/2$ on the inducing representation both give zero. The hypothesis on absent blocks supplies vanishing when the tempered parameter has no such block. The top derivative data and the signs in the chain cover the remaining lengths.

`FamilyPositive` and `FamilyNegative` specify the corresponding projection of the normalized Jacquet module to the ordered GL data, its composition factor identity with the word and the identification of the terminal induction. For each induction with these data, the statement gives a nonzero intertwiner from the relevant irreducible. In the positive word the terminal label is the mixed standard quotient. In the negative word it is the selected inducing occurrence. The construction of the projection data is outside this statement.

The hypotheses use the two Jacquet equalities in `MixedComponentSelect.FamilySelected`. The family condition enters through the choice of the tempered tail. The projection tests still concern the full Jacquet modules.

The selection uses `MixedComponentSelect.FamilyInput`. Its temperedness test is confined to the residual group and the groups of standard degree greater than two. The calculation uses the selected occurrences with that degree restriction.
