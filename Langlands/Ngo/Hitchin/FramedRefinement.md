# A framed square on the normalized split cameral cover

For the marked-point calculation of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Proposition 4.10.3, pp. 72–73, one needs the component
singled out by the two coordinates of the split mark. This module derives a
local lifting result from the pullback description of the cover, étaleness
on the regular open and the normality of a smooth scheme over a field.

`RegularTorusFrame.splitPoint` uses `MarkedSplitCameralProof.split_mark`
to obtain a point of the split cameral cover from a toral lift and an
outer frame. Its uniqueness gives compatibility with restriction. For a
framed modification the restriction to the mark is the unique point with
the specified coordinates and parameter (`splitPoint_unique`).

`FramedModification.lift_open_part` applies `MarkedModification.lift_open`
to the inverse image of the regular locus. The map to the split cameral
cover need only be an open immersion after restriction to that locus. The
new lift agrees with the specified point at the mark. On the overlap it
induces the original frame restricted to the refined square, as recorded in
`ComponentLift.overlap`.

For a smooth separated curve base changed to a field, assume that the split
cover is Noetherian, the toral cover is étale over the regular open and the
outer cover is étale. Over that open the split cover is smooth over the
field and hence normal, so `split_normalization_regular` shows that the
normalization there is an isomorphism. For any open part of the
normalization containing the chosen point, `FramedModification.lift_normalized`
therefore gives a `ComponentLift`. The graph of the lift is an open sheet
because it is a section of an étale map. In particular one may take the
open connected component containing the point when the components are open.
