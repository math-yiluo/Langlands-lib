# Finite coordinates for Borel sections of determinant type

`BorelTwist` records covariance of a section $\phi$ under the entire standard parabolic, with factor $\delta^{1/2}(q)\xi(\det q)$. Here the character $\xi\circ\det$ on the ambient group must be an `IsAutomorphicTwist`. For the rank-two Borel, `BorelDeterminantType.borelTwist` deduces this from determinant type on the Levi and invariance under the parabolic quotient subgroup. Write the image of $q$ as a unipotent element times the image of its Levi projection. The unipotent element fixes the section on the left and contributes neither a determinant nor a height factor. The height assertion follows by computing the height power of the product and cancelling the nonzero height power at the identity. The character properties follow from `determinant_character_properties` and triviality of the determinant on unipotents. The choice in `exists_borelTwists` is independent of the test function.

For a maximal Iwasawa compact $K$ and an adelic test invariant on the left by the infinite part of $K$, `borelTwist_span` gives a common finite-dimensional span for the induced convolutions after removing the determinant twists. This is uniform over the sections and the complex inducing parameters. It follows by applying `CompactDeterminantLift.convolution_span` to the lift constructed in `KPRankTwoCompactDeterminantLift` and the common left invariance near the identity supplied by `eventually_left_fixed`.

Given a `StandardExpansion` for each of these sections, `borelCoordinates` applies `exists_convolutionCoordinates` to this span. There are finitely many twisted inducing forms $v_r$, sampling points $x_s$ and constants $a_{rs}$ such that each untwisted convolution $u_{j,\lambda}$ has the expansion
$$
u_{j,\lambda}=\sum_r b_{jr}(\lambda)v_r,\qquad
b_{jr}(\lambda)=\sum_s u_{j,\lambda}(x_s)a_{rs}.
$$
The coefficients are meromorphic in the inducing parameter. The points, forms and matrix can depend on the test function.
