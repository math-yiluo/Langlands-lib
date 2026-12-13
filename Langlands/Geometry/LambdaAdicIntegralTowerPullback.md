# Projection formulas for pullback of integral towers

The integral pullback of derived direct-image cohomology is natural in
the source and target coefficient morphisms. The source formula uses
naturality of the adjunction unit, and the target formula uses naturality
of the composition isomorphism for direct image.

The pullback of a tower limit is defined using the comparison from
pullback of the limit to the limit of the pulled-back levels. Composing
with a projection is the pullback of the projection followed by the
level comparison and the level's coefficient map. This follows from
the defining formulas of `limit.post` and `limMap` on projections and
naturality of `singleUpperStarIso`.

`integralTowerCohomologyIso_pullback_of_levels` uses these identities to
deduce the pullback square for a morphism of towers from the square at each
level. The target cohomology projection map is invertible, so proving
equality after it and every limit projection suffices. The compatibility
on the étale side uses the defining projections of `limMap`.
