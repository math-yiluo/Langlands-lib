# Descent of a geometric torus embedding in a quasi-split group

Let $K$ be an algebraic closure of a field $F$ of characteristic zero. Let $H$ be an affine quasi-split group scheme locally of finite type over $F$ with Galois pinning data over $K$. Denote the associated rational torus by $B$ and its geometric inclusion by $j:B_K\to H_K$. Let $S$ be a commutative group scheme over $F$ that becomes a split torus over $K$, and fix an isomorphism $f:S_K\to B_K$.

`PairTorusDescentStatement` supposes that for every $\sigma\in\operatorname{Gal}(K/F)$ there is a point $n\in H(K)$ with

$$
\operatorname{Int}(n)\circ j=j\circ\sigma(f)\circ f^{-1}.
$$

Here $\sigma(f)$ is transport by the canonical descent isomorphisms. The conclusion provides an $F$-homomorphism $i:S\to H$ and a point $g\in H(K)$ with $i_K=\operatorname{Int}(g)\circ j\circ f$.

This is an auxiliary form of the torus realization needed in the existence argument of R. Kottwitz, *Stable trace formula: elliptic singular terms*, Lemma 9.7, p. 396. It keeps the identification of the source torus as part of the data so that one can transport a prescribed point on that torus.
