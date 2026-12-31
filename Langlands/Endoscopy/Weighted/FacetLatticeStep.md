# The depth-zero lattice index across one grid step

`Chart.Coordinates.lattice_relIndex_of_noCrossing` proves
`LatticeStepStatement` from `FacetIndexBounds`. This is the one-sided
version of the support test in `Chart.Coordinates.Gridded.detect`.
Ties at the final endpoint are allowed, so the proof works on the
intersection without requiring a containment of the endpoint lattices.

For \(v\) in the open segment from \(p\) to \(q\), the roots increasing
from \(v\) toward \(p\) are exactly those decreasing from \(v\) to \(q\).
On the depth-zero lattice at \(v\), retain the leading coefficients just
on those roots. If a retained coefficient vanishes, the corresponding
valuation is strictly above its bound at \(v\). A finite valuation is on
the grid, so `NoCrossing` against the toral coordinate of value zero
implies that the valuation meets the bound at \(q\). Conversely, on these
roots that bound is strictly stronger than the one at \(v\). The other
bounds are automatic. Thus the kernel is exactly the intersection.

The support condition is invariant under the transport permutations since
the position shifts cancel between \(v\) and \(q\). Restricting to this
support preserves the fixed grade and acts as the identity on the indicated
part. Surjectivity of the leading map onto the grade, from
`Chart.Realizes.leading_range`, now determines the image. The kernel index
formula gives its cardinality as the required relative index.
