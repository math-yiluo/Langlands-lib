# Block products enlarged by their centralizer

Let $\alpha:\prod_i G_i\to M$ be a homomorphism from a finite product,
and write $Z$ for the centralizer of its image. `blockCentralizerProduct`
is the homomorphism $(z,g)\mapsto z\alpha(g)$ from $Z\times\prod_i G_i$.
Its image contains the image of each single coordinate and every element
commuting with all the coordinates. The latter follows by expanding a tuple
as the ordered product of its single coordinates with `blockOrderedProduct_single`.
The same identity proves continuity of $\alpha$ from continuity on the individual
coordinates when multiplication in $M$ is continuous.

Suppose the enlarged map is surjective and $w_i:D_i\to G_i$ are continuous
surjective homomorphisms. Precomposing on the block factors gives `pullback`.
Its single coordinate images agree with those for $\alpha$ and it remains
surjective by choosing a preimage in each factor. This supplies an
`IsBlockQuotient` presentation for the original coordinate maps.

`blockCentralizerProduct.compactBlockTest` applies this construction when
$M$ and the $D_i$ are second countable locally compact Hausdorff groups.
The centralizer is closed and inherits these properties. The compact average
criterion of `KPLeviCompactAverage` now gives simultaneous block tests for
an isometric action with continuous orbits and compact integrated action on a
nontrivial complex Hilbert space. This internal reduction lets the auxiliary
groups $D_i$ supply Haar measures even when local compactness of $G_i$ has
not been assumed.
