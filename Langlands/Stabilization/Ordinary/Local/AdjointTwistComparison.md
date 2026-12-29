# Comparing two realizations of inner twists

Arthur, *A stable trace formula III*, §7, proof of Lemma 7.2, p. 100,
uses isomorphisms of forms compatible with the prescribed inner twists
up to conjugation. `AdjointTwistComparisonStatement` gives the comparison
for the ambient groups once the cocycles are related by a given element.
The condition on a Levi is separate.

Let $q:G\to A$ be an adjoint quotient over a field $F$ of characteristic
zero. Write $K$ for an algebraic closure. Suppose $H$ and $J$ have
identifications $e:H_K\to G_K$ and $d:J_K\to G_K$ satisfying
`IsAdjointTwist` for the cocycles $a$ and $b$ respectively. Denote
their maps on geometric points, `twistChart`, by $\phi_e$ and $\phi_d$.
If $t\in A(K)$ satisfies
$$
t a_\sigma=b_\sigma\,\sigma(t)
\qquad(\sigma\in\operatorname{Gal}(K/F)),
$$
there exists an isomorphism $f:H\to J$ over $F$ such that
$$
\phi_d(f(h))=\operatorname{Int}(t)(\phi_e(h))
\qquad(h\in H(K)).
$$

The cocycle relation on $t$ gives equivariance of the geometric
comparison, which suffices for descent by smoothness and affineness.
In particular, setting $t=1$ compares realizations of the same cocycle
without changing the geometric coordinates.
