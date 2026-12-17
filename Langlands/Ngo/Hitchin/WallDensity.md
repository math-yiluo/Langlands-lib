# Smoothness over generic parameters from density along walls

`Langlands.Ngo.Hitchin.smoothAtGeneric_of_wallDensity` gives a dimension
argument for the incidence calculation of Ngô Bảo Châu, *Le lemme fondamental
pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §4.7, proof of
Proposition 4.7.1 and Lemma 4.7.3, pp. 65–66. It applies once smoothness has
been established off the walls and on a dense subset of the inverse image of
each wall. It works directly with the relative smooth locus.

Let $h:Y\to Z$ be finite and $p:Z\to B$ smooth of relative dimension one
with $B$ locally Noetherian. Let $a:Y\to T$ be an open morphism and $W_i$
closed subsets of $T$ with dense complements. Write $q=p\circ h$. Suppose
that $q$ is smooth away from the union of the sets $a^{-1}(W_i)$ and that
every open meeting $a^{-1}(W_i)$ contains a point of $a^{-1}(W_i)$ where
$q$ is smooth. Then $q$ is smooth at every point over a generic point of
an irreducible component of $B$.

Indeed, consider a point $y$ over such a generic point $b$. If $y$ lies on
$a^{-1}(W_i)$, it is in the closure of the smooth part of this inverse image.
That part is locally closed. On an affine Noetherian neighbourhood of $y$,
the closure of a locally closed subset is the union of the closures of its
points. Thus a smooth point $z$ on this inverse image specializes to $y$.
Since $a$ is open, the complement of the inverse image is dense and open,
so the same argument gives $x$ outside the inverse image specializing to $z$.

All three points map to $b$, since it has no proper generalization. Their
images under $h$ form a chain of specializations in $Z_b$, a scheme of
Krull dimension at most one by smoothness of relative dimension one.
Hence two consecutive images coincide. The finite map $h$ has discrete
fibres, so the corresponding consecutive points coincide. As $x$ and $z$
lie on opposite sides of $a^{-1}(W_i)$, it follows that $z=y$.
