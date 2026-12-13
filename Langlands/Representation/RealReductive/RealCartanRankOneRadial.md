# The constant quadratic eigen-equation at a real Cartan wall

Let the fixed Lie algebra at a Cartan element have a single pair of opposite
real roots in addition to the Cartan algebra. Fix the normalized root triple
and a splitting of the tangent space into the conjugacy directions and the
fixed algebra. Take a distribution on a neighborhood of zero in the fixed
algebra satisfying `IsExponentialSliceQuadraticEigenDistribution`, with
complex eigenvalue $e$. This is the equation after the square-root density
normalization and the constant shift of the eigenvalue described in
`HarishChandraExponentialWeightedSliceEigen`.

`exists_rankOneExponentialSliceRadialFactor` gives a product neighborhood of
zero in the common Cartan kernel times the quadratic coordinate $q$, and a
positive orbit box above it. In this box the normalized pullback factors
through integration in the orbit coordinates. Its factor $S$ satisfies

$$
S\big((2c)^{-1}(4q\partial_q^2+2\partial_q)g+\Delta_Zg\big)=eS(g),
$$

where $c$ is the pairing of the two opposite root directions. The predicate
`IsRankOneExponentialSliceRadialFactor` records both properties.

The small vectors $(u,v,y)=(t,-t,t)$ have $q=uv+y^2=0$ and positive $u$
for $t>0$. Openness around one such vector gives the required box, with the
same interval for $u$ and $y$. The factorization comes from the fixed
adjoint fields. The orthogonal splitting of the quadratic operator gives
the test identity of `RankOneNullQuadraticEquation` after subtracting the
central Laplacian. Profiles of mass one then give the displayed equation.
