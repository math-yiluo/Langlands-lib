# Separating a point by divided differences

Let $f=(f_1,\ldots,f_n)$ be polynomials in $n$ variables over a field $k$.
Let $A$ be a commutative $k$-algebra and $x\in A^n$. A `JacobianSeparator`
is a polynomial $H$ with coefficients in $A$ satisfying
$$
H(x)=\det(\partial_j f_i)(x), \qquad
H(y)=0 \quad\text{if }y\ne x\text{ and } f(y)=f(x),\quad y\in A^n.
$$
`jacobianSeparator_exists` constructs such a polynomial whenever $A$ is a
domain. The construction requires no division by values of the coordinates
or the determinant, so it works over rings of integral elements.

The proof constructs a row $g_p$ for each polynomial $p$ such that
$$
p(y)-p(x)=\sum_j g_{p,j}(y)(y_j-x_j),\qquad
g_{p,j}(x)=\partial_j p(x).
$$
Start with the zero row for a constant and add rows for sums. For $p X_i$
use $X_i g_p+p(x)e_i$. The product rule proves the diagonal identity.
Form a matrix with rows $g_{f_i}$ and take its determinant. At $x$ the matrix
is the Jacobian. At every other point $y$ of the same fibre the nonzero
vector $y-x$ is in its kernel, so its determinant is zero.
