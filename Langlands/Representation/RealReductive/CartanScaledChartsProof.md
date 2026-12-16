# The scaled determinant estimate on regular Cartan conjugates

Work in the reductive structure of the norm-one group, which has inner type and trivial split component. Choose a root frame, a separating functional and a gallery for the given theta-stable Cartan. Apply `cartanRegularCoordinates` in the chosen Lie algebra basis. The gallery bounds put the final left multiplier in a fixed compact set and control the sizes of the parameters. Apply `cartanLengthMatrixBounds` to the defining and adjoint matrices and use `cartanCoordinateScales` to produce positive scales with the required logarithmic bounds.

Let $C$ be the bound on the flag scales and the determinant of the conjugator $K$, let $k$ be the number of gallery steps, and let $Q$ be the modulus of the final positive minor. The product formula for the scales and the squared Jacobian identity give, by nonnegativity,

$$\prod_j s_j=(C^k/c)|J|\sqrt{|D_G(g)|}\,|\det K|\sqrt Q,$$

where $c>0$ is the chart constant. Here the discriminant of the norm-one group agrees with the ambient discriminant. The projection onto the final positive coordinates gives exactly the determinant in `sphericalXiZeroMinor`, so $\sqrt Q\,\Xi_d(g)\le H(1+\ell_G(g))^b$. Use $1+\ell_G(g)\le 2(n+1)$ and double the resulting constant for strict inequality, since the spherical function and all scales are positive.
