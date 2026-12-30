# Descent modulo the integral points of a conjugated centralizer

This is a general descent lemma for the local calculation in
Halleck-Dubé, Lemma 16.21, pp. 159–160. It uses the connected model
criterion `unramifiedSubgroupCoset` and the centralizer comparison from
`UnramifiedOrbitModel`.

Let $L$ be the inertia fixed field of a nonarchimedean local field $F$.
Let $x$ be a rational Lie element and let $k\in G(L)$. Suppose the
centralizer of $k\cdot x_L$ is represented by $t:T\to G_L$ with a
smooth connected integral model whose units are the preimage under $t$
of a subgroup $U\subseteq G(L)$. Consider

$$B=k^{-1}(U\cap t(T(L)))k.$$

The subgroup `conjugatedUnits t U k` is this $B$, defined over any field
as the inverse image of the intersection under conjugation by $k$.

Assume that $k\sigma(v)k^{-1}\in U$ for all $v\in B$ and all
$\sigma\in\operatorname{Gal}(L/F)$. Then every Galois-fixed coset
$gB$ has a rational representative.

To see this, represent the centralizer of $x$ over $F$ and base change
it to $L$. Conjugation by $k$ identifies that group with $T$ by
uniqueness of the representing subgroup. Retarget the given model along
the inverse isomorphism. The calculation `retarget_conj` identifies the
preimage condition on its units and their image $B$ in the ambient
group. Naturality of the Galois action and the assumed stability give
the unit stability required by `unramifiedSubgroupCoset`. This argument
allows $k$ outside $U$.
