# Rational matrix adjoints for a second-kind involution and its twists

For an involution $\theta$ on a possibly noncommutative coefficient algebra,
`matrixStar` sends $X$ to $X^*$ with $(X^*)_{ij}=\theta(X_{ji})$. Applying
$\theta$ to the entries in a matrix product reverses their order, giving
$(XY)^*=Y^*X^*$.

`IsMatrixAdjoint` expresses an involution $\sigma$ in a rational algebra
isomorphism $e$ to matrices with a specified hermitian unit $g$ by
$$e(x)^*g=g\,e(\sigma(x)).$$
If $u$ is a symmetric unit for $\sigma$, `IsMatrixAdjoint.twist` keeps $e$
and $\theta$ and uses $g\,e(u)$ for the hermitian twist. Symmetry of $u$
gives the hermitian condition. The adjoint equation follows by canceling
$e(u)e(u^{-1})$.

`exists_matrixAdjoint` obtains such data for any finite dimensional simple
rational algebra with a second-kind involution. Apply the Wedderburn–Artin
theorem over the center, and use `isCentral_of_matrix` to see that the
resulting division algebra is central over the same field. The involution
transported to the matrix algebra acts on scalars by the nonidentity
restriction of $\sigma$ to the center. Thus `exists_hermitian_normalForm`
from `MatrixInvolutionNormalForm` gives the coefficient involution and a
hermitian unit $G$ with transported involution $X\mapsto G X^* G^{-1}$.
Take $g=G^{-1}$ for the convention above. Restriction of scalars gives the
rational matrix isomorphism, and additivity gives rational linearity of the
coefficient involution. It moves the image of a scalar moved by $\sigma$,
so it too is of the second kind.
