# Transport of based root data

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.11, p. 16, use the identification of the pinned objects
attached to two components of a real K-space. `BasedTransportStatement`
is the underlying comparison on root data, formulated over fields to
separate the effect of the group isomorphism from the space translation.

Let $p,q$ be split pinnings of affine groups $G,H$ over a field $k$,
and let $E:G\to H$ be an isomorphism. `InducesBased p q E e` means that
some isomorphism $A$ in the same inner class as $E$ induces $e$ on the
based root datum. More precisely, $A$ carries the chosen tori to each
other via $t$, the weight map of $e$ is $\chi\mapsto\chi\circ t^{-1}$
on the entire character lattice, and $e$ identifies the simple supports.
Inner equivalence here means that $E^{-1}A$ is fppf locally inner.

`basedTransport` chooses the equivalence by `SplitPinning.exists_inner_comp_based`.
The statement characterizes this equivalence uniquely by `InducesBased`.
It depends only on the inner class, takes the identity to the identity
for a fixed pinning and respects composition with any third pinned group.

For Galois pinning data over an extension $K/k$ of affine groups locally
of finite type, take an isomorphism $E$ after scalar extension. `InnerGalois`
requires the pullback of $E$ by each $k$-automorphism of $K$ to be inner
equivalent to $E$. Under this condition the same `basedTransport` intertwines
the two star actions. This general formulation follows from the inner
Weyl criterion and the star-action comparison for torus-compatible
isomorphisms.
