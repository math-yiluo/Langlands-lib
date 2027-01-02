# Strongly regular companions on a prescribed torus

Let $H$ be an affine connected reductive group over an infinite field
$k$. Let $i:T\to H$ be a maximal torus representing the full
scheme-theoretic centralizer of a rational Lie vector $X$.
`LieCompanionStatement` gives a rational point $t$ of $H$ whose full
centralizer is represented by the same inclusion $i$.

For any affine group $G$ over $k$, take a local group isomorphism
$e:H\to G$ over a test scheme $U$ and any point
$a:\operatorname{Spec}A\to U$ over $k$. Write $W$ for the extension
of $X$ to the commutative $k$-algebra $A$. `TransportsLieAtTest e a W Y`
requires equality of $Y$ with the image of $W$ on dual-number points.
The test over $U$ for this map is obtained by extending $a$ along
$A\to A[\varepsilon]/(\varepsilon^2)$. The statement gives a unique
such $Y$ in the Lie kernel. Its stabilizer in $G(A)$ is precisely the
centralizer of $e_a(t_A)$.

This is a companion construction for the Lie obstruction argument in
Waldspurger, *Le lemme fondamental implique le transfert* (1997),
§10.2, pp. 213–214 and §10.9, p. 224. The result is derived from the
existence of strongly regular points of a prescribed maximal torus
over an infinite field and naturality on dual numbers. Quantifying
over all tests permits use both over an algebraic closure and over its
tensor product with the adeles. Galois conjugacy of the two images
requires additional information about the isomorphism.
