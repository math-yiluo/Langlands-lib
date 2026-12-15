# The outside levels in block coordinates

`kpTailIn` inserts the level factors from the complement of the selected places and a second finite set $S$, taking the identity elsewhere. Reading off coordinates identifies its range with `kpOutsideLevel` for the union. A single selected factor gives `RestrictedProduct.mulSingle`, and inserting a tuple on $S$ alone gives the same family for any choice of disjoint selected places.

For an action on a Hilbert space precomposed with `restrictIn` to the complement of $S$, `fixedSpace_kpTailIn` identifies the fixed subspace under the image of this inclusion with the fixed subspace for the outside level of just the selected places. In fact restricting an element of this larger subgroup to the complement of $S$ gives an element of the smaller subgroup and preserves its action by idempotence. The reverse inclusion of fixed spaces follows directly from containment of the subgroups.

This identifies the projection from compact averaging in `kpBlockWeight.action` with the projection in `KPSummandProductTraceStatement` when $S$ is the archimedean set. The fixed space argument itself does not require compactness or completeness.
