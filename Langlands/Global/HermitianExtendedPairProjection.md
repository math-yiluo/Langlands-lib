# Joint projection of a finite Hermitian fiber

`blockCompensationSet` consists of the points $y$ of an additive subgroup
$U$ for which the image of $U$ under `finitePlaneLinear` at $y$ contains
every difference of `finiteBlockTuple` values on a given set $T$. This
set of middle coordinates is compact if $U$ is compact. For each difference
the condition is closed by projecting a closed set along the compact factor
$U$, and arbitrary intersections preserve closedness.

For a normalized family on a nonempty finite diagonal block with invertible
symmetric entries over a simple rational division algebra with involution
of the second kind, `IsNormalizedPlaneFamily.absolutelyContinuous_pair`
proves that the image of each finite fiber measure under `finiteBlockPair`
is absolutely continuous with respect to product additive Haar measure.

The proof generalizes `HermitianPairProjection`. Inside a compact open box
use a countable clopen basis in the block variable. Intersect each basis
set with the block factor and pair the result with its compensation set.
`IsNormalizedPlaneFamily.ae_local_pair` applies on all the resulting
rectangles simultaneously outside a null set. At almost every point,
`IsNormalizedPlaneFamily.ae_plane_section` supplies a continuous linear
section. Its values on sufficiently small level differences belong to $U$,
so some basis rectangle covers the point. A compact subset of positive
measure of any proposed exceptional set fits into such a box by
`exists_extendedRectangle`, yielding a contradiction.

Finally `IsNormalizedPlaneFamily.ae_isCoprime_pair_det` applies
`FiniteAdeles.ae_isCoprime_det` to left multiplication by a chosen block
entry and by the middle coordinate. Shifting the block by the constant
one vector or the middle coordinate by one changes the corresponding
endomorphism by the identity and leaves the other fixed. Absolute
continuity transfers coprimality to each finite fiber.
