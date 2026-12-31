# Lifting a regular toral point equivariantly

Let $K/k$ be a finite extension of finite fields, $D$ a based root datum
and $w$ an action of $\Gamma=\operatorname{Gal}(K/k)$ on its character
lattice by integral linear automorphisms. Assume the Weyl group order is a
unit in $k$ and that $|k|$ exceeds the number of roots.
`exists_regular_equivariant` produces a regular toral point $X$ over $K$
with $\sigma(X(\chi))=X(w(\sigma)\chi)$. Apply `exists_regular_frobenius`
to the inverse of the character action of arithmetic Frobenius and iterate
its formula, since arithmetic Frobenius generates $\Gamma$.

For a commutative ring $O$ with action $s$ of $\Gamma$ by ring
automorphisms, `traceLift` is the following integral linear map on the
character lattice for $a\in O$ and a lattice map $Y$ into $O$.

$$\chi\longmapsto \sum_{\sigma\in\Gamma}
 s(\sigma)\big(a\,Y(w(\sigma^{-1})\chi)\big).$$

It is equivariant by reindexing the sum by left multiplication.
If $q:O\to K$ is an equivariant ring map, $Y$ lifts $X$ and $q(a)$ has
trace one, each reduced summand is $\sigma(q(a)) X(\chi)$. Hence
`traceLift_reduce` identifies the reduction of the sum with $X$.

For surjective $q$, `exists_lift_regular` applies this construction to a
linear lift obtained by projectivity of the character lattice. It lifts a
trace-one scalar using surjectivity of the finite separable field trace and
of $q$. This gives an equivariant lattice map into $O$ whose reduction is
nonzero on every root, even when the extension degree vanishes in $k$.
The construction is derived to produce unramified toral coordinates with
regular reduction.
