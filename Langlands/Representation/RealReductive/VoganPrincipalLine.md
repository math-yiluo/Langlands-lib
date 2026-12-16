# The character line for direct derived induction

Fix `h : γ.HasThetaStableData Q P δ ν`. The character `δ` acts on the
complex line. Transport along the isometry to its universe lift gives
`liftedCharacter` in `max u v w`. Its action is still scalar multiplication
by `δ`, and the spaces of intertwiners from finite dimensional compact
representations are finite dimensional.

`principalModule` is the Harish-Chandra module of normalized induction of
this lift at `ν` in the Levi of `Q`. Apply `mixedInput` to the normalized
real parabolic coefficient of the lifted character to get `principalLine`,
which includes the determinant twist for `Q`. The underlying space is the
Harish-Chandra space of the character. By finite dimensionality this is the
whole lifted line. Inclusion followed by the inverse transport defines
`principalLineEquiv`, which gives `principalLine_finrank`.

By `standard_normalized_iff` and admissibility, standard induction of
`principalModule` is characterized by the derived right adjoint along
`Q.mixedMap P` in degree `Q.degree` applied to `principalLine`. This is
`standard_principal_iff`, with no restriction on the output universe.

For `principal_decomposition`, compactness of the zero Levi for a minimal
pair makes the character unitary. Transport preserves unitarity and
irreducibility. The Levi of `Q` is of inner type, so the unitary stage
of the nonpositive exponent has the orthogonal decomposition supplied by
`unitaryStageOfNonpositive_decomposition`. The inverse transport identifies
the input with the original character, and
`isStagedInductionDecomposition_of_orthogonal` gives the pieces for this
specific `principalModule`.
