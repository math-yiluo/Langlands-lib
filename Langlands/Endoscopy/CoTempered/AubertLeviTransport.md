# Restricting a transported tensor constituent

These elementary transport results isolate the GL action needed to apply
`cuspidalTerm` to a constituent detected by `levi_detect_term`. In product
coordinates $e:L\to\mathrm{GL}_n(E)\times H$, `productAction` is the
pullback of $\rho\boxtimes\sigma$. Write $j(g)=e^{-1}(g,1)$.

`second_topology` obtains the topological group, Hausdorff, locally compact
and totally disconnected properties of $H$ from those of $L$. The map
$h\mapsto e^{-1}(1,h)$ is a continuous homomorphism with continuous left
inverse given by the second coordinate of $e$, hence a closed embedding.
`smooth_subquotient` obtains smoothness of an underlying subquotient by
passing first to the subrepresentation and then to its surjective image.

Let $Y=e^*(\rho\boxtimes\sigma)$ be irreducible, $a$ a topological
automorphism of the GL group and $b$ a GL element. Restrict $Y$ along
$g\mapsto j(b\,a(g)b^{-1})$. Since the tensor product is nonzero,
$\sigma$ has a nonzero vector $z$. In `first_subquotient` the map
$$
v\longmapsto \rho(b)v\otimes z
$$
intertwines $a^*\rho$ with this restriction. It is injective since
$\rho(b)$ is invertible and a pure tensor of two nonzero vectors over
$\mathbb C$ is nonzero. Its inverse on the range exhibits $a^*\rho$ as
a quotient of a subrepresentation.

Suppose $t:L\to M$ is a topological group isomorphism, $(t^{-1})^*Y$
occurs in $Z$ on $M$, and $f:\mathrm{GL}_n(E)\to M$ satisfies
$t^{-1}(f(g))=j(b\,a(g)b^{-1})$. In `transported_first`, restrict the
subquotient along $f$ and use transitivity with `first_subquotient`.
This shows that $a^*\rho$ occurs in $Z\circ f$ using only the specified
action of $t^{-1}$ on the first factor.
