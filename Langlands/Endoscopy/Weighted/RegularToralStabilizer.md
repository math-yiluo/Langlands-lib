# The maximal torus of a rational point of a regular Lie class

The argument for injectivity in Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §5.4 (4), p. 154, uses the centralizer
of a regular Lie element in the larger Levi. The decomposition in
§4.4 (1), p. 144, also uses this centralizer. `RegularToralStabilizerStatement`
expresses the underlying regularity fact for the character coordinates
of `stableToralClass`.

Let $G$ be given with a Galois pinning over an algebraic closure $K$ of
a field $F$ of characteristic zero. Suppose that $X$ is a Lie coordinate
on the pinned torus $T_0$ with nonzero value on every root. For each
rational $Y$ in the corresponding geometric orbit, its full Lie-element
centralizer in $G$ is represented by a maximal $F$-torus $j:T\to G$.

More precisely, take any such representation by a commutative group
scheme and any $g\in G(K)$ carrying $Y$ to the image of a tangent vector
of $T_0$ with the specified character values. There is a unique
isomorphism $c:T_K\to (T_0)_K$ with
$$
  (j_0)_K\circ c = \operatorname{Int}(g)\circ j_K,
$$
where $j_0$ is the pinned inclusion. In particular the assertion keeps
the conjugator that witnesses membership in the stable class.

The reason the full centralizer is relevant is that the identity
component alone would not control all rational stabilizers. In
characteristic zero the Weyl group acts freely on regular toral
vectors, and the scheme centralizer of the geometric vector is the
pinned torus. Conjugation transports that description to $Y$ and
descent gives its rational centralizer.
