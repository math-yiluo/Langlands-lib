# Gluing lifts of changes of frame

Let $q:H\to G$ be a homomorphism of smooth affine group schemes over $S$ and $R$ a $G$-torsor. The module derives a lifting criterion from the modification theorem for torsors and the extension of structure group. Its application is to curves, but the gluing argument uses only an open piece and a complement of finitely many rational points.

## A single modification

Suppose $R$ has frames on a modification square, with the frame on the étale piece equal on the overlap to the frame on the open piece translated on the left by $q(g)$. The lemma `of_modification` applies `torsorModificationStatement` to $H$ and $g$ to produce an $H$-torsor $P$. Extend $P$ along $q$ using `Along.exists_extension`. Equivariance makes the induced frames on the extension have transition $q(g)$. Uniqueness in the modification theorem for $G$ gives an equivariant isomorphism from this extension to $R$. Composing gives the desired map from $P$ to $R$ along $q$.

## Local frames

Fix a frame $s$ over an open piece $U$. A `Chart` records an étale morphism $D\to S$, its overlap with $U$, a frame $t$ on $D$ and an $H$-valued lift of the transition from $s$ to $t$. The open immersion of the overlap in $D$ has image the inverse image of $U$, hence gives a pullback. `Chart.restrict` pulls back the transition equality along the map to this pullback.

If a closed immersion complementary to $U$ lifts to $D$, `Chart.lift` applies `etaleMarkedNeighborhood`. Shrinking around that lift gives an isomorphism over the reduced closed complement. The restriction of the lifted transition now gives a modification on an excision square.

`Chart.assemble` takes coproducts of the étale pieces and of their overlaps. The latter coproduct maps by an open immersion onto the correct inverse image. The frames and transitions descend by the coproduct property, and the transition identity can be checked on each summand.

In `of_charts` the complement consists of finitely many points, each with a chosen rational lift in its chart. Index the points by a finite ordinal. The map from the coproduct of copies of the field spectrum to $S$ is injective, and every restriction to a summand is a closed immersion since it is a section over the field. Thus it is a closed immersion by `isClosedImmersion_of_finite_coproduct`. The chosen lifts give a lift to the assembled chart, so `Chart.lift` applies.
