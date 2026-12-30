# Compatible displacements at two positions

This module extends the direction argument in `FacetWildDirections` to pairs of positions. The aim is to move both positions while keeping certain differences of shifts constant, even when several different relations specify which differences matter.

The blocks are the roots in `R` and a toral block `none` of shift zero. A shift is tame if its denominator is prime to the prime $p$. `Vanishes R p v x` means that the displacement $x$ is zero on each block whose shift at $v$ is tame. A `Link` from $v$ to $w$ is a relation between their blocks satisfying four conditions.

* Each block on either side has a neighbour.
* The two toral blocks are related.
* The difference of shifts on each edge is tame.
* Every displacement vanishing on the tame blocks at $w$ pulls back to one vanishing on the tame blocks at $v$, with equal displacements across each edge.

`Link.comp` composes these relations by adding tame differences and pulling back twice. `Link.index` makes the permutation of roots under transport into a link when its shifts are tame. The pullback uses the weight action.

## Loops and simultaneous compatibility

For a link from $v$ to itself, `Link.loop` shows that every invariant direction has equal values across all edges. Choose one neighbour for each root. If it is toral, use the input root itself as the substituted root. In this case the input shift is tame, so every allowed direction already vanishes on that root. The resulting function on roots defines a `Substitution`. Indeed, pullback realizes the substituted values by a direction, and if all substituted values vanish then the pullback vanishes on every block. Each output block has a neighbour, so the original values vanish too. Invariance identifies the pulled back values with the original values, proving the claim for every edge of the link.

Given links in both directions and the rank and prime bounds, `aligned` takes an invariant direction $y$ at $w$ from `exists_invariant` and pulls it back along the given forward link to $x$ at $v$. Composing any reverse link with that forward link gives a loop at $w$, proving agreement along every reverse link. Composing the given reverse link with any forward link now gives agreement along every forward link. A loop at $v$ followed by the given forward link likewise preserves $x$. Finally, tameness of the shift differences on the forward link and of the root values of $w-y$ implies tameness of those of $v-x$.
