# External cup products and arbitrary finite bases

Let $\ell$ be prime and $K$ a separably closed field of positive
characteristic different from $\ell$. Let $X$ be proper over $K$ and
let $Y$ and $Z$ be separated of finite type over $K$. Suppose
$p:Z\to X$ and $q:Z\to Y$ exhibit $Z$ as the product over $K$.
Write $H(T)$ for `cupRing ℓ T` and $F=\overline{\mathbf Q}_\ell$.
The three $F$-algebra structures are required to have scalar maps
`cupScalar`, as in `CupAlgebraStatement`.

`CupTensorStatement` asserts that the ordered external cup product

$$
H(X)\otimes_F H(Y)\longrightarrow H(Z),\qquad
x\otimes y\longmapsto p^*x\,q^*y
$$

is a linear isomorphism. It also gives a coordinate form for **every**
finite basis $(b_j)_{j\in I}$ of $H(X)$. Each class on $Z$ is uniquely
$\sum_j p^* b_j\, q^*y_j$ for $y_j\in H(Y)$. The basis can mix degrees.
The statement concerns vector spaces and makes no assertion about
multiplication on an ungraded tensor product.

This linear algebra step derives from the Künneth calculation for
the action in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§7.4–7.5, especially Proposition 7.5.1 on printed p. 122. For the
action of an abelian variety one wants to choose a basis adapted to
the exterior algebra. The distinguished family of `CupKunnethStatement`
comes from a splitting at the point. The tensor product description
allows that choice of splitting to be dropped.
