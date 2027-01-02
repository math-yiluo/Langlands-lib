# Geometric exchange on adjacent pairs

`ArthurNormalization.AdjacentExchanges` requires
`LeviParabolic.HasRadicalExchange` for both specified quotient measures
at each ordered pair of chamber distance one in the fixed-Levi
parabolic set. This is the geometric input to the compact adjunction
argument for normalization in Arthur, *The Endoscopic Classification
of Representations*, §2.3, pp. 82–83.

`AdjacentExchanges.adjacentLineTests` supplies the line tests of
`PadicAdjacentRegularityStatement` for a parameter indexed by `Fin d`.
It assumes a second-countable Hausdorff locally compact nonarchimedean
group with its Borel structure, a smooth inducing representation with
an invariant positive form and `HeightData` at every parabolic in the
set. In particular the same compact open $K$ gives the Iwasawa
factorizations and the height vanishes on the corresponding compact
Levi projections. The input family must be meromorphic for $K$ and
realize the integrals with the given measures. The scalar inputs are
`ReflectedBlockPairs`, a `WeightPartition`, orientation of the weights
at each parabolic, and the `PlancherelOn` comparison for the frame
normalizing factors.

The product part of each test follows directly from the assumed
comparison. For the other part, use the ambient Haar measure giving
$K$ mass one. `HasRadicalExchange.reflectedCompactPair` gives compact
adjunction on a nonempty open set from the two separate realization
regions. Apply `ReflectedCompactPair.dense_adjointTests` with the two
compact restriction spaces. The one separating Levi has opposite
weights by `WeightPartition.oppositeWallWeights`. The resulting
`ReflectedBlockPairs.norm_adjacent` identity holds along every
imaginary displacement of the imaginary base point in a real
direction, giving the required density condition on norms.

The result neither constructs the exchange coordinates nor proves the
Plancherel comparison. It treats the line tests independently of the
height condition on a wall.
