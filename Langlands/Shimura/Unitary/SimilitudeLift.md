# Lifting similitudes along compatible ring embeddings

`AlgebraInvolution.liftSimilitude` lifts a similitude along a pair of ring maps preserving the involution and the scalar action, assuming the map of algebras is injective. The input consists of a lift $a$ of the underlying algebra element and a unit $r$ lifting the multiplier. The similitude relation shows that $\sigma(a)r^{-1}$ maps to the inverse of the given element. Injectivity gives both inverse identities and the similitude relation upstairs.

This construction gives `mem_range_map_iff_lifts`. For scalar extension along an injective ring map, flatness of the algebra makes the tensor map injective, yielding `mem_range_baseChangeMap_iff`. These are direct consequences of the defining equation in `Similitude` for use in integral point comparisons.
