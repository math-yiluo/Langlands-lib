# Singular limits of rational matching pairs

For one occurrence of the matching relation of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, I.2.4, pp. 34–35, take
the closure of `regularPairs` in the **product** of the two rational point
spaces. These pairs consist of a regular source point and a related target
point downstairs. `singularPairs` selects the limits whose target is outside
the strong norm locus. The name refers to the target condition alone.
This gives a localization argument for I.4.11(i), pp. 95–96, and the
use of descent in I.4.12.

## Geometry of the limits

`matched_of_mem_closure` lifts a strong point in the closure of the matched
locus through the open auxiliary projection. Its lift lies in the closure
of the lifts of matched points. On the preimage of the strong locus there
is a continuous map into the space of strong rows, and there the matched
rows form a closed set. This gives a rational match at the original point.
Since the matched locus is open in the ambient target, its frontier has
no strong points. It follows that `singularPairs` is the intersection of
the closure of `regularPairs` with the preimage of this frontier, hence
closed.

`Parameters.pairBoundary` consists of the target parameter values attained
on these pairs. It is contained in `Parameters.boundary`. For Hausdorff
parameters the equalities on rational matching pairs extend to their
closure by continuity. One obtains exactly the same set of values using
the source parameter.

## Tests and transfer

`BoundedNorm.support_pairs` uses the compact nonzero set of a locally
constant source test. Intersect its product with the compact target bound
with the closure of `regularPairs`. Every nonzero row has a representative
in this compact set of pairs. Indeed, the matching sum gives an actual
source point with nonzero test value, and moving the target within its
geometric class preserves the norm relation to that same point.

Under `BoundedNorm` and `SliceVariation`, `transfer_of_vanish` gives a
transfer for any test vanishing at all source points of `singularPairs`.
The compact set just constructed then projects entirely into the strong
locus, so compact lifting and `transfer_compact` apply without parameter
data or descent. The resulting stable test is nonzero only above strong
points.

For general tests `Parameters.germs_of_pairs` assumes in addition a
Hausdorff zero-dimensional chart and forward descent at `pairBoundary`.
At other parameters, the image of the singular pairs in the compact set
is closed and avoids the given parameter. A clopen neighborhood disjoint
from that image gives a source cutoff, preserving every matching sum in
the neighborhood. The compact set of pairs above the neighborhood has
only strong targets. Compact transfer of the cut test gives the required
germ. This leaves the norm bound, slice variation and the indicated
singular descent calculations as hypotheses.
