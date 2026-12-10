# The image comparison for the flattened segment operators

The permutation `ξ` restores copy order from the flattened source. The permutation
`ν` takes the same source to grouped order. With `V = ν ξ⁻¹`, `R` the grouped
reversal and `T = ξ ν⁻¹`, the refined reversal from copy order is `T R V`. The
full refined operator from the permuted source is `T R ν`.

`refinedImageAtPoint` obtains holomorphy of `V`, `R`, `T` and the compositions
from copy order through the inversion bounds. An inversion of a product is
already an inversion of the first factor or is an inversion of the second factor
on the ordered pair obtained after the first factor. The discrete-series gap gives
holomorphy of the operators from the permuted source.

At the point, the discrete-series cocycle factors the value of the refined reversal through
`N(R)` and then `N(T)`. The I.8 image inclusion places the image of `N(R)` inside
that of `N(Rν)`. A second use of the cocycle identifies the image of `N(T)N(Rν)`
with the image of the full refined operator. `refinedImageAtPoint_of_discreteSeriesCocycle`
chooses the two values from their regular presentations and supplies the inclusion
for that pair. `refinedImageAtPoint` obtains the same result from the cocycle on
all irreducible admissible blocks.
This uses the regrouping of MW §I.11, printed pp. 641–643.
