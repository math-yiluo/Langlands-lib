# Comparing two lattice determinants by evaluation

This is a linear algebra step for the discriminant and conductor comparison in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.7.5, p. 47, and
Corollary 3.8.3, p. 49. It permits determinant calculations after embedding
the disc ring into an extension, for instance into the field of a branch.

Let $R$ be a commutative ring, $S$ a commutative $R$-algebra, and let
$M,N$ be free $R$-modules with bases $b,c$ indexed by the same finite set $I$.
For $f:M\to N$ and $E:N\to S^I$ linear over $R$, `evaluationRows` puts
the coordinates of each evaluated basis vector into a row. If $F$ is the
matrix of $f$ and $A,B$ are the rows of $E\circ f$ on $b$ and $E$ on $c$,
`evaluationRows_comp` expands each $f(b_i)$ in $c$ to give
$A=F_S^{\mathsf T}B$. Taking determinants proves `det_evaluationRows_comp`.

Suppose now $R=K[[t]]$ for a field $K$, $R\to S$ is injective, and
$\det(A)^2,\det(B)^2$ are the images of $uD,vt^m$ respectively, with
$u,v$ units in $R$, $D\ne 0$, and $m$ a natural number. Then
`order_of_evaluationRows` proves injectivity of $f$ and
\[
  2\operatorname{ord}_t(\det F)+m=\operatorname{ord}_t(D).
\]
Indeed the determinant identity descends to $(\det F)^2vt^m=uD$ in $R$.
Its right side is nonzero, so multiplication by $F$ is injective on coordinate
vectors. Taking orders gives the formula since the two units have order zero.
The argument does not assume that $S$ carries a valuation.
