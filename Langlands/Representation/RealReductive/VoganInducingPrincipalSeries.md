# The inducing principal series for theta-stable data

Given `γ.HasThetaStableData Q P δ ν`, `minimalPrincipalSeriesData` takes
the character line of $\delta$ and the prescribed exponent $\nu$ in the
real Levi of $Q$. This is the inducing representation in the definition
`VoganCharacterData.IsInducingPrincipalSeriesDecomposition`. The construction
connects the root and character conditions of `Vogan.ThetaStableData` to
the minimal principal series of `AlgebraicMinimalPrincipalSeriesSubrepresentationStatement`.

The centralizer condition on the split part in the noncompact eigenspace
of the real Levi is exactly minimality of $P$. The zero Levi of $P$ is
therefore compact by `compactSpace_zeroLeviSubgroup`. The character is
continuous by the data, so its values have modulus one. Multiplication by
each such value is a linear isometry on the complex line, and the line is
irreducible because it has only two subspaces.

Assume also that the real Levi of $Q$ is of inner type. The root inequalities
in the theta-stable data make the real part of $\nu$ weakly negative. Applying
`exists_isStagedInductionDecomposition` to the character line yields the
finite family and its sum in `exists_isInducingPrincipalSeriesDecomposition`,
with the given parabolic, character and exponent. This conclusion concerns
the inducing modules in the Levi, before cohomological induction to the
ambient group.
