# Orthogonal coordinates on regular subspaces

Let $D$ be a division algebra over $\mathbb Q$ with involution $\theta$.
Write $P$ for `diagonalPair` with coefficients fixed by $\theta$.
`IsRegularDiagonalSubspace` says that a rational subspace $W$ is closed
under right multiplication by $D$ and that for every nonzero $x\in W$
there is $y\in W$ with $P(x,y)=1$.

For $D$ finite dimensional, `IsRegularDiagonalSubspace.exists_diagonal`
gives a finite index type $\kappa$, symmetric unit coefficients $d_i$,
and a rational linear map $f$ from $D^\kappa$ with range $W$ such that
$$
P(fx,fy)=\sum_{i\in\kappa}\theta(x_i)d_i y_i.
$$

This is a Gram–Schmidt argument derived from `diagonalPair_swap` and the
scalar and addition laws for `diagonalPair`. If all self-pairings in a
nonzero $W$ vanished, a pair with $P(x,y)=1$ would give $P(x+y,x+y)=2$,
which is nonzero in $D$. Choose $u$ with $a=P(u,u)\ne0$. Subtracting
$u(a^{-1}P(u,y))$ from $y$ puts it in $T=W\cap\ker P(u,-)$ and preserves
its pairing with each $x\in T$. Thus $T$ is regular and has strictly
smaller rational dimension. Induct on this dimension, taking the empty
index type for the zero subspace. Adjoining the coordinate $u$ to the
map for $T$ gives the required range by the same subtraction formula.
Orthogonality eliminates both cross terms in the pairing.
