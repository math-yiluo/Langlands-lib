# A power map in fixed-product spectral coordinates

The internal calculation in `KPArchPowerJacobian` supplies a Jacobian for
complex triangular orbital integrals. When adjoining a column to an invertible
triangular matrix, one can use the singular squares (the eigenvalues of the
Gram matrix) as variables. Their product is fixed by the diagonal. This
module treats the resulting real coordinate formulas algebraically and
differentially. It does not require a choice of eigenvectors.

Write $x=(x_1,\ldots,x_k)$ for the old singular squares. The intended new
ones are $u=(u_0,y_1,\ldots,y_k)$ where $u_0=P/\prod y_j$ and $P$ is the
prescribed positive product. This is `withProduct P y`. For distinct positive
$x_i$ put $d_i=\prod_{l\ne i}(x_i-x_l)$ (`nodeFactor`). Then `columnSquares`
is the map

$$t_i(x,P,y)=-\frac{\prod_{s=0}^k (x_i-u_s)}{x_i d_i}.$$

Its motivation is a rank-one update of $\operatorname{diag}(x,0)$ by the
outer product of the new column with itself in a diagonalizing basis. At
$x_i$ the updated characteristic polynomial has value $-x_i d_i$ times the
squared modulus of coordinate $i$ of the column. The Jacobian identities
below are for the explicit formula, independently of the spectral
interpretation or positivity of $t$.

Let $V$ denote the determinant of the Vandermonde matrix.
`columnSquares_jacobian` proves, for injective $x,y$ with nonzero entries,

$$|\det D_y t|=\frac{|V(u)|}{|V(x)|\,|\prod_j y_j|}.$$

The product rule gives the derivative entry
$(1-u_0/y_j)\prod_{l\ne j}(x_i-y_l)/d_i$. The numerator products form a
matrix obtained by multiplying the Vandermonde matrix at $x$ by the coefficient
matrix of the monic nodal polynomials omitting one $y_j$ each. Evaluating
at $y$ instead gives a diagonal matrix of determinant of absolute value
$|V(y)|^2$. This uses `abs_prod_nodeFactor`, which splits the ordered pairs at
each node by their order and exchanges the indices in one of the products.
Thus the coefficient determinant has absolute value $|V(y)|$. Removing
the row and column factors yields the formula, since the differences with
$u_0$ complete $V(y)$ to $V(u)$.

For $n>0$, `powerDiff` is $q_n(a,b)=\sum_{i=0}^{n-1}a^i b^{n-1-i}$, and
`powerWeight` is $W_n(x)=\prod_{i<j}q_n(x_j,x_i)$. Both are positive on
positive inputs, including coincident arguments. By the geometric sum
identity, $V(x^n)=W_n(x)V(x)$ for componentwise powers. For positive $P$
and positive injective $x,y$, `columnSquares_pow_jacobian` proves

$$|\det D_y(t(x^n,P^n,y^n))|=
 n^k\frac{W_n(u)}{W_n(x)}|\det D_y t(x,P,y)|.$$

Indeed, the diagonal derivative of $y\mapsto y^n$ contributes
$n^k(\prod_j y_j)^{n-1}$ by the chain rule, cancelling the change in the
multiplicative density. This comparison is local. For an integral identity
one must also identify the domains and images of these maps.
