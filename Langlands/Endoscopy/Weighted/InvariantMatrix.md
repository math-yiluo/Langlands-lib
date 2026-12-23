# Matrices for twisted invariant coordinates

For a set of basic toral invariants $T$ and an action $\delta$ of $\Gamma$
on the root datum, write $M_g(i,j)$ for the coefficient of $X_j$ in the
transport of $X_i$ to the generator algebra. The definition `Compatible`
for a tuple $x$ in a $k$-module with action $r$ is the family of equations
$$
 r_g(x_i)=\sum_j M_g(i,j)x_j.
$$
The matrix is the identity at $1$, and entries between different weights
vanish by preservation of weighted homogeneity.

For `LinearAction` these coefficients describe the entire transport. In
fact `expand_linear` decomposes any ordinary homogeneous polynomial of
degree one by comparing coefficients. Every exponent with nonzero
coefficient has weight one for the constant weight function one, so it is
a single variable to the first power. Applying this to the transported
generators gives `LinearAction.expand`. Since rows record the images of
generators, the transport for $ab$ expands the transport for $b$ first
and then applies $a$ to its terms. Thus $M_{ab}=M_b M_a$.

Evaluation at any tuple in a commutative algebra now gives the same
linear combinations. In particular `rational_iff_matrix` identifies the
rationality test for a quotient point with the equations above, with
Galois acting on values and its image in the unramified quotient indexing
the matrix.
