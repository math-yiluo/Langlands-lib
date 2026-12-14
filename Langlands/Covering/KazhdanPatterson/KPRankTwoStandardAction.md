# The standard rank-two tests on spherical subrepresentations

Let the degree $n$ have absolute value one in a nonarchimedean local field containing a primitive $n$th root of unity. Assume normalized integral splitting and the twist-zero torus law for the Hilbert pairing or its inverse. Let $L$ be a genuine smooth representation with a nonzero integral fixed vector and an embedding in the principal series of $P$. Write $z$ for `P.rankTwoSphericalPair` and $q$ for the residue field cardinality.

`KPPrincipalSeriesCharacter.hasRankTwoStandardAction` proves `HasRankTwoStandardAction` for these data. Under unitarizability, $z$ satisfies `RankTwoMoments.Hermitian`. For every Haar measure and every integral fixed vector, the two operators of `kpCoverStandardTest` at indices one and two act by

$$
\sqrt q\,(z_0+z_1)\qquad\text{and}\qquad z_0z_1,
$$

respectively. Both operator identities hold without unitarizability.

The image of $n$ in the residue field is nonzero because $n$ is a unit in the valuation ring. This gives the tame hypothesis in `rankTwoSphericalPair_bounds`, which proves Hermitian symmetry, and in the fixed-line argument. For a nonzero fixed vector, its principal-series image forces the ambient central character to be trivial on the integral center. This gives the spherical model and its recursion. The proof pulls the functional of `exists_rankTwoPrincipalFunctional` back along the embedding and uses injectivity to transfer uniqueness of the fixed line. Applying `rankTwo_cornerAction` then gives the sum of the two power parameters for the first double coset multiplied by its covering half modulus. The first standard test also divides by the linear half modulus at $(1,0)$, which is $1/\sqrt q$ by `kpDiagonalHalfModulus_sq_pow` and nonnegativity. The zero vector follows by linearity. For the second test, `kpCoverStandardTest_last` gives the double coset of a central scalar power lift. Its operator is the scalar action computed by `rankTwoSphericalPair_scalar`.
