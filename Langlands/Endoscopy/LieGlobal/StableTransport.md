# Transport of commutative Lie centralizers

Let $G$ be an affine group of locally finite type over a field $k$, and let $K/k$ be Galois. Suppose $X,Y\in\mathfrak g(k)$ are conjugate under $G(K)$, and suppose $i:T\to G$ and $j:U\to G$ represent their respective full centralizers, with $T,U$ affine and commutative.

`StableTransportStatement` gives a unique $k$-group isomorphism $e:T\to U$ satisfying `TransportsLie`. This means that for **every** $g\in G(K)$ with $\operatorname{Ad}(g)X_K=Y_K$ one has an equality of group scheme morphisms

$$
j_K\circ e_K=\operatorname{Int}(g)\circ i_K .
$$

Moreover $\chi\circ j\circ e=\chi\circ i$ for every homomorphism $\chi:G\to A$ into a commutative $k$-group scheme. In particular, restrictions of rational characters agree under this identification.

The motivation is the single centralizer torus for rational orbits in a stable class in J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §10.9, p. 224. This derived algebraic step treats two rational vectors of the same group. The character equality is relevant to restricting adelic points to the norm-one subgroup.
