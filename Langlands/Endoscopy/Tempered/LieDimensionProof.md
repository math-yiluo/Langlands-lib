# Counting constraints on infinitesimal isometries

`Langlands.Endoscopy.Tempered.lieDimension` derives lower bounds from the
matrix realizations of AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Appendix A.3. Its two arguments work over characteristic-zero fields.

For symplectic and orthogonal matrices consider the linear map
$X\mapsto D(X)=X^tJ+JX$ on matrices of size $N$. Order the index set via
an equivalence with `Fin N`. If $k$ is the number of positions strictly
above the diagonal, use the bijection from two copies of these positions
and one copy of the diagonal to all positions to get $2k+N=N^2$.

For symmetric $J$, the matrix $D(X)$ is symmetric. Its vanishing follows
from the $k+N$ equations on and above the diagonal. For alternating $J$,
$D(X)$ is skew-symmetric and its diagonal entries vanish, leaving $k$
equations. Rank-nullity gives a lower bound by subtracting the number of
equations from $N^2$. The signs of the antidiagonal give the two transpose
identities for the split groups, and symmetry of the rational form gives
the even orthogonal one.

In the unitary case write $J$ for the signed antidiagonal, $X^H$ for
conjugate transpose and $X^*=J^tX^HJ$. Since $J^H=J^t=J^{-1}$ and $J^2$
is scalar, we have
$$
(X^*)^H J=J^t X J^2=JX,\qquad JX^*=X^H J.
$$
Subtracting shows that $P(X)=X-X^*$ satisfies the Lie equation
$P(X)^H J+JP(X)=0$. For the nonzero trace-zero element $\tau=(0,1)$ of
the quadratic extension, $P(\tau X)=\tau(X+X^*)$. If both $P(X)$ and
$P(\tau X)$ vanish then $X=X^*=-X$, hence $X=0$. Thus
$X\mapsto(P(X),P(\tau X))$ is an injective $F$-linear map from the full
matrix space to two copies of the Lie algebra. The domain has dimension
$2n^2$ over $F$, giving the last bound.
