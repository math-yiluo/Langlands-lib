# The geometric orbit embedding over a Levi

The normalization comparison in Mœglin–Waldspurger I.6.3 (13), p. 164, motivates this derived construction. Work with the maximal tori and covers of `LeviPinningSquare` for $M\to G$ and the compatible factorization of the torus inclusion through $M$ as in `LeviPinningExtension`. Write $J=G_{\rm sc}\times_G M$.

* `torus_preimage` identifies the preimage condition needed on geometric points. If a point of $M_{\rm sc}$ maps into the ambient covering torus in $J$, projection to $M$ places its image in the common maximal torus. Transporting the coordinate by the inverse torus isomorphism and using the pullback defining the smaller covering torus gives a lift.
* For a reductive source $S$ with chosen derived cover and a morphism $L:S\to J$, `lift_square` compares two maps from $S_{\rm sc}$ to $J$. One goes through $M_{\rm sc}$ by functoriality applied to the projection of $L$ to $M$. The other uses $S_{\rm sc}\to S$ followed by $L$. They agree over $M$ by functoriality. Their projections to $G_{\rm sc}$ agree after projection to $G$ by the pullback relation. Cancel the derived inclusion and then the central isogeny, using connected reductivity of the source. `lift_points` evaluates the equality on geometric points.
* For the extended pinning, `conjugation` deduces compatibility with the torus, conjugation and division of cochains from the adjoint coordinate identities, Galois compatibility of conjugation through $M$, and local constancy.

Given a restriction of the Lie splitting along $S_{\rm sc}\to S$ and an orbit embedding induced by $L$, `pullback` combines these geometric facts to supply `LieSplitting.Restriction.Pullback`. Existence of the restriction itself is a hypothesis here.
