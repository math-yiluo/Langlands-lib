# Factoring the trace on one summand

`kpSummandProductTrace` proves `KPSummandProductTraceStatement`. Restrict the right action to the summand $X$, and act by the restricted product through its finite part. The complementary part acts through the pure archimedean subgroup by `kpArchPartMem`. The two actions commute, and invariance under both gives invariance under the whole cover by the complementary product identity and surjectivity of the cover map. Hence the actions are jointly irreducible. Orbit continuity follows by restriction and composition with the continuous single-coordinate maps.

## The projection outside the tests

A nonzero vector in the archimedean subspace $W$ gives nonzero fixed space at some outside level, since deleting the infinite coordinates preserves membership in a level family. At an unselected finite place, any nonzero intertwiner from the irreducible model is injective. It sends a nonzero vector on the fixed line to a nonzero fixed vector of $X$. Codomain restriction of intertwiners retains density by `kpDenseRestrictedIntertwiners`. Thus `kpIsotypicHeckeBound` makes each compressed translation scalar. At infinite places the finite part acts trivially.

Apply `kpOutsideLevelCompression` to obtain a nonzero orthogonal projection $P$ for the prescribed outside level. The compression of each translation is a scalar times the product of its selected coordinate actions followed by $P$. The inverses of the given local group isomorphisms express those coordinates in the test groups.

## The trace identity

At each selected place the same density argument shows that operators agreeing on all occurrences agree everywhere, since the kernel of their difference is closed. Distinct coordinate actions commute by disjoint support. The inclusion of $W$ is a nonzero intertwiner for its irreducible restricted archimedean action. Finally, the test operator $L$ commuting with the finite action also commutes with $P$, since both $L$ and its adjoint preserve the outside fixed space. These are precisely the inputs to `kpFiniteProductTrace`, yielding the trace class assertion and the product formula.

`kpSummandProductTraceData` also records the separation by local occurrences, commutation between distinct places and commutation with the outside projection used in this argument.
