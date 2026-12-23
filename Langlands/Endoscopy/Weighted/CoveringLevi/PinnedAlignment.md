# Pinned alignment and shifted classes for a covering Levi

`CoveringLevi.PinnedAlignment` identifies the common covering Levi with
the pinned group by one group scheme isomorphism for all the faces.
The action at each twist is identified with the action on the rational
Lie vectors of the covering Levi. The [matched expansions](MatchedExpansion.md)
come with orbit transports to the [pinned target](PinnedLieTarget.md),
character transports and compatibility of the maps on Lie vectors.
The restriction of the character and neutral conjugacy are hypotheses.

`PinnedAlignment.vector` is the embedding given by the differential of
the isomorphism. For a chosen twist, `PinnedAlignment.ShiftedMatch`
identifies the toral point of a [shifted class](../ShiftedRefinement.md)
with the point of the target. The presentation uses the vector obtained
by applying this differential to each representative. The identification
of barred automorphism groups intertwines the finite action on the target
with the star action of the barred pinning.
