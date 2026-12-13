# Trace and pullback along a finite geometric torsor

The identity in `ProEtaleTorsorTracePullbackStatement` expresses the composite
of the covering trace and proper pullback on compactly supported cohomology
as a sum over the deck group. Its geometric origin is the trace for finite
étale coverings in SGA 4, Exposé XVII, §6.2, in the pro-étale setting of
Bhatt–Scholze, *The pro-étale topology for schemes*, §6.8.

The theorem `proEtaleTorsorTracePullback` specializes
`proEtaleGaloisTrace_comp_compactPullback` to `torsorProjection X Q`.
It uses `galoisActionUnitTransport` to identify each Galois action component
with transport by the adjunction unit along the corresponding map.
Finiteness and surjectivity follow from `hQ`, and
the total space belongs to the étale site. The action
\(a\mapsto \mathrm{deck}(Q,a^{-1})\) has the required multiplication law by
`deck_inv_comp_deck_inv` and is Galois by `isGaloisAction_deck_inv`.
The resulting trace is `proEtaleTrace` by definition. `compactPullback_app`
identifies the pullback along the projection with `proEtalePullback`.

Reindex the sum by the equivalence \(a\mapsto a^{-1}\). At the index
\(\gamma=a^{-1}\), `overEndOfComp` and `torsorDeck X Q γ` bundle the same
scheme map over the field. After `compactPullback_app` the two summands agree
definitionally, including the inverse upper-star composition isomorphism and
the transport along \(\pi\circ\sigma_\gamma=\pi\).
