# Proof of contraction by the principal torus

`signedContraction` proves `SignedContractionStatement`. For $j<k$ the
inverse conjugation multiplies entry $(j,k)$ by $t^{2(k-j)}$. Taking
$t=s^m$ with $|s|<1$ sends each such entry to zero. An upper unitriangular
matrix keeps its other entries, so its conjugates tend entrywise to the
identity. The embedding of the units into the complete matrix algebra
then gives convergence in the group. This step uses the operator norm.

For the two estimates use the maximum entry norm on matrices. In the
strict upper part the inverse weights have norm at most $|t|^2$ for
$|t|\leq 1$. In the lower triangular part the forward weights have norm
at most one. Each bound for the entries therefore holds for the norm of
the matrix. Transport conjugation to $Y$ through $i$. The operator norm
bounds for $i$ and $i^{-1}$ give both estimates on $Y$ with the same
positive constant $1+\|i^{-1}\|\,\|i\|$.
