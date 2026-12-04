# Products of consecutive decreasing block socles

The decreasing normalized induction of a segment surjects onto the normalized
product of the socles of consecutive subsegments, ordered from the terminal
subsegment to the initial one. Each coarse block size is divisible by the
segment's cuspidal rank.

`nonempty_segmentInduced_iso_subsegments` implements induction in stages
for this cut. It identifies the source with the product of the decreasing
subsegment inductions. The opposite-endpoints statement gives a surjection
from each of these to the corresponding socle by its decreasing head
description. `SegmentEdge.productInduction_map_surjective` gives the
surjection on their normalized product. The construction is used for
juxtaposed segments in Zelevinsky's Proposition 4.6.
