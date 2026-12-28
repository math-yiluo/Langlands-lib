# The inducing representation on the identity piece

For the standard induction of AGIKMS, Definition 6.4.1 and Theorem 6.5.1 (p. 114), the sorted row uses a zero-exponent representation containing the selected tempered member. This internal argument describes the full inducing representation which occurs in the identity piece of opposite Jacquet restriction.

`splitResidual` adds the given inclusion and the inclusion of the kernel of the retraction. The inverse splits a vector into its projection and its difference from the lifted projection. In `StarMiddle.residual_pieces`, surjectivity gives the single member, which always applies for even $b$. Otherwise, the difference construction exhibits a nonzero kernel. The odd case assumes composition length at most two for the residual representation and Jordan–Hölder multiplicity one for the marked member. Length additivity then makes the kernel irreducible. Product additivity of multiplicities excludes an equivalence of the kernel with the selected member.

`SortedModel.Refined.identity_piece` tensors this splitting with the ordered GL representation, distributes over the direct sum and returns to the actual coarse Levi by its group equivalence. The second member remains irreducible by Schur's lemma on the GL side. If the two coarse members were equivalent, restriction to the residual subgroup would give equivalent tensors with a common nonzero trivial multiplicity space. Cancelling that space in `recoverSecond` contradicts the residual calculation.

The conclusion describes the full inducing representation. Identifying it with a graded quotient and separating the other grades are further steps. No rank-one length bound or multiplicity theorem for odd $b$ is presumed proved here.
