# The upper unipotent radical and restriction to a standard Levi

Let $U$ be the upper unipotent radical and $H$ a standard Levi of a similitude group. Write $A$ for the radical of the corresponding parabolic. The definition `SimilitudeModel.radicalComplement` realizes the product decomposition

$$ A\times (U\cap H)\longrightarrow U,\qquad (a,v)\longmapsto av^{-1} $$

as a homeomorphism. The inverse in this formula agrees with the convention in `HarmonicAnalysis.closedRestrictCharacter_eq_mul_of_decomposition`.

## Construction

In each matrix factor, the block diagonal projection of an upper unitriangular matrix is upper unitriangular. Removing it by right division leaves a matrix in the parabolic radical. The two subgroups have trivial intersection, so the factors are unique. The reversed block condition on the conjugate factor ensures that the inverse adjoint preserves both families of subgroups. By uniqueness, it fixes the block diagonal projection of a fixed tuple. This lets `leviComponent` recover a similitude of multiplier one. Continuity follows from continuity of the block diagonal projections and the embedding into the product of matrix groups. These facts give `radicalComplementEquiv`.

## Consequences

`BorelData.RadicalComplement` abstracts this decomposition with $A$ closed and normalized by $H$. It gives the factorization needed for `BorelEmbedding.UnipotentDecomposition`. When $U$ is unimodular, the product formula for the Haar modulus gives

$$ \frac{\delta_U(t)^{1/2}}{\delta_{U\cap H}(t)^{1/2}}=\delta_A(t)^{1/2} $$

on the common torus, where each modulus refers to conjugation by $t$. The right hand side extends to a character on $H$, so the ratio is invariant under the Weyl group of $H$. In the similitude model with $2$ invertible, unimodularity follows from the compact subgroup exhaustion. For nested standard Levis the analogous ratio is the quotient of the two ratios relative to the ambient group.

This is a matrix and Haar measure derivation of the restriction identities used in the argument with the Levi of the absolute value of a character in Labesse, Duke Math. J. 61 (1990), Proposition 8, pp. 525–526.
