# Invariant values from local lifts

Let $G$ be an affine group over $R$, let $j:D(M)\hookrightarrow G$ be a
closed diagonalizable subgroup, and let $r:G\to Z$ be a morphism of
$R$-schemes. Suppose that for every test scheme and every pair of points
$g,h$ with the same image under $r$, the point $hg^{-1}$ is in the image
of $j$ on that test scheme.

`InvariantBoundStatement` concerns an $A$-point $x$ of $G$ and an
$R$-subalgebra $B\subset A$. Suppose $r(x)$ comes from $z\in Z(B)$, and
that $z$ lifts along $r$ on a flat surjective cover locally of finite
presentation. Then every degree-zero function for left translation by $j$
takes a value in $B$ at $x$.

The assertion is an application of descent to the affine quotient by a
closed diagonalizable subgroup. For an inverse orbit map and the subalgebra
of bounded sequences, it provides a way to verify the invariant bound in
`BoundedNormStatement` from a lift of the orbit value.
