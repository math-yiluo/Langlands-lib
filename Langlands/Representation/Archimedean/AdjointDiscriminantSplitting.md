# Splitting the real adjoint discriminant

This module derives two formulas for the absolute coefficient of the adjoint characteristic polynomial at the Lie rank. Both use `charpoly_eq_mul_restrict` on invariant complementary subspaces.

If the quotient by the center has nondegenerate Killing form, the center and the derived ideal are complementary. The adjoint endomorphism is zero on the center. On the derived ideal it is the adjoint action of `derivedPart x`. The ambient characteristic polynomial is therefore the derived one multiplied by $X^{\dim Z}$. Taking the trailing degree and using regular elements first in the derived ideal and then in the ambient algebra gives the rank shift $\dim Z$. Thus `realAdjointDiscriminant_derivedPart` gives equality of the two discriminants.

If $\operatorname{ad}s$ is semisimple, its kernel $M$ and range $P$ are complementary. For any $y\in M$ the two blocks of $\operatorname{ad}y$ are the adjoint action on $M$ and `adjointCentralizerTransverseAction` on $P$. The rank $r$ of $M$ equals the ambient rank by `lieRank_adjointCentralizer`. The first characteristic polynomial is divisible by $X^r$. After removing this factor, taking the constant coefficient yields
$$
 D_L(y) = D_M(y)\,|\det(\operatorname{ad}y|_P)|.
$$
`inverseSqrtAdjointTransverseDeterminant` is the reciprocal square root of the absolute determinant. The inverse square-root product identity holds even when a factor vanishes, with the convention that the inverse of zero is zero.
