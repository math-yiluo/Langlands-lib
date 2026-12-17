# Change of families and gluing

Let $b:T\to S$, and suppose the span $U'\leftarrow K'\to D'$ over $T$
maps to $U\leftarrow K\to D$ over $S$ by a commuting diagram above $b$.
In `FppfTorsor.Patch.BaseChange`, `pull` and `pullPairs` restrict patches
along this diagram, respectively for torsors and for torsors equipped
with matching equivariant maps. They first use `Refinement` over $S$,
then the chosen inverse of `view` or `viewPairs` to pass to the pulled-back
group and action over $T$. These constructions allow maps of pieces that
are not fibre products.

`pullRestrictIso` and `pullRestrictPairsIso` identify the restriction of a
pulled-back global object with the pullback of its patch. When restriction
is an equivalence for each of the two spans, use its chosen quasi-inverse
as the gluing functor. Then `glueIso` and `gluePairsIso` identify the
pullback of the glued object with the object glued from the pulled-back
patch. These are natural isomorphisms, so the identifications respect
arrows of patches as well.

This is an internal categorical consequence of the comparison isomorphisms
for restriction. First pass through the common span over $S$ and use the
unit of the equivalence `view` or `viewPairs`. Then precompose with the
inverse of restriction over $S$ and use its counit. The unit over $T$
gives the asserted comparison with gluing. Effectiveness of restriction
on each span is a hypothesis of this last step.
