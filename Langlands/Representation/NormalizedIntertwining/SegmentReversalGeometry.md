# Coordinates for the internal reversals of segments

In the diagram of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*,
Annales scientifiques de l'École Normale Supérieure 22 (1989), §I.8 and
§I.11, the permutation \(w\) reverses each segment separately. The
coarse blocks of `segmentBlockShape` are the segments, and
`segmentRefinement` cuts each of them into copies of the original
representation's rank. The consecutive flattening is `segmentShape`.

The proof uses the lexicographic numbering of the segment positions.
Positions in distinct segments keep their relative order under \(w\).
Positions in the same segment change order under the finite reversal.
`prod_segmentReversal_inversions` uses this description to regroup a
product over the inversions of \(w\) into the product over the local
inversions in each segment.

`segmentInversionCoordinatesEquiv` keeps both scalar entries of an inverted
pair and records the segment containing them. Relabeling the scalar coordinates
and currying into a family of functions preserve the product measure. For
currying, the pullback of a scalar rectangle is a product of the rectangles
in the separate segments, so the measure of each rectangle is unchanged.
