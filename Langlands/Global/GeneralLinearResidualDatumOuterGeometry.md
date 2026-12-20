# The ordered region for the residue joining the first and last slots

`InDominantResidueRegion j h z` requires that $z$ be weakly decreasing
and that $z_a-z_l<1$ whenever $(a,l)\ne(j,h)$. The definition places no
additional restriction on $z_j-z_h$. It isolates a region where the
cofactor of the $(j,h)$ wall in `dominantCofactor` stays nonzero.

For a `HeightIntervalChart` the function `realSlots` lists the real
coordinates of its plane in the original order. The formula
`planeParameter_re_top` identifies each coordinate with the real top of
its interval minus its slot index. This is affine in the real centre,
so a segment of centres maps into the segment of real slot vectors.

Suppose the chart has one interval of length two and the others of
length one. Assume that at a given centre the real slots are strictly
decreasing and the first and last differ by one. Then both this real
vector and the vector obtained by setting the centre to zero lie in the
region for the first and last slots. For the first vector, strict order
gives strict inequality for every other gap. For the second, the two
slots of the double interval differ by one already at the given centre.
They must therefore be the extreme slots by strict order. At zero they
have values $1/2,-1/2$ and all other slots have value zero.

`InDominantResidueRegion.segment_bounds` controls every vertical plane
over the real segment between any two points of this region. For each
factor of the cofactor take the lesser of the two endpoint values of
$1-(z_a-z_l)$. It is positive, and convex interpolation bounds the
absolute real part of the complex factor from below by it. Multiplying
these minima supplies one positive lower bound on the whole segment.
The proof also records weak order and a common bound on real coordinates.
This argument follows from the slot geometry and the explicit product
in `GeneralLinearResidualDatumDominantResidue`.
