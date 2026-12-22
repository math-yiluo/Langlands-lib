# The pinned Lie factor of a covering Levi

The declarations in `CoveringLevi` use [the root comparison for a covering Levi](../DiagramLeviRoots.md).

`PinnedLieTarget` collects the inputs of [the pinned Lie orbit](DiagramLieCancellation.md) at a rational vector $X$ in the Lie algebra of the pinned covering group. These include a finite Galois splitting field inside the separable closure by a specified embedding, a matched root chart with its folding and [covering Levi roots](../DiagramLeviRoots.md), the action `DiagramLieGalois`, and a `LiePinnedSplitting` with torus $T_0$.

`orbit` is the factor `DiagramTorusMatch.leviPinnedOrbit`. Its character is the positive descended Tate character at `dual`. The calculation `dual_apply` evaluates this element on the geometric cocharacters given by the splitting. Transport through the lattice identification recovers the restriction of the diagram parameter to the covering lattice.

`RootTransport` compares a [matched source](MatchedPinning.md) to this target. It requires a bijection between the two sets of symmetric Lie root indices, maps of their root fields over $F$, and compatible root characters. Each target root value and its denominator are the images of their source counterparts multiplied by the same nonzero scale. In `term` the scale cancels and the field map preserves the quotient. In `product` reindexing the finite product therefore gives equality of the two Lie $\Delta_{II}$ values at the respective matched points.

For an orbit transport pulling back the character and a [compatible change of pinning](../OrbitPinningTransport.md), `base_eq` now identifies the two Lie base values. It uses the product calculation for the root term and the transported inverse splitting class for the other term. Existence of the root and pinning identifications for specific twists is a separate geometric input.
