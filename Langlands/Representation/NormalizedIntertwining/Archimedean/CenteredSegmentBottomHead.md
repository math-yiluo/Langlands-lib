# Deleting the lowest entry of a centered segment

`CenteredSegmentBottomHeadNonseparationStatement` concerns two segments
whose lower and upper endpoints are not separated by at least one in the
same direction. Choose the segment with lexicographically minimal lower
and upper endpoints. If this segment has at least two entries, deleting its
lowest entry preserves nonseparation. The deletion raises the lower
endpoint by one and leaves the upper endpoint fixed. Any separation in the
original direction would already have held before deletion. Separation
in the other direction would require an original lower-endpoint tie, in
which case the upper-endpoint comparison excludes that separation.

The fine entries of the shortened tuple keep their labels and complex
exponents. The proof reflects the exponents by \(z\mapsto-\bar z\) and
reverses the entries within each segment. In those coordinates the deletion
is a top deletion, so the top-deletion identifications give the required
labels and exponents after reflection back. A rotation of the fine positions
lets the order on the surviving entries be followed by the deleted entry.
When the deleted entry is minimal, this order is decreasing.

These are endpoint and reindexing facts for the segment quotients in the
point argument of Mœglin–Waldspurger, §I.8(ii).
