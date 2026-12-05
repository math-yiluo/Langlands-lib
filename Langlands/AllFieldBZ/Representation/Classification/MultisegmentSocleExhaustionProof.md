# Exhaustion by ordered multisegment socles

`multisegmentSocleExhaustion` proves `MultisegmentSocleExhaustionStatement F T`
for every nonarchimedean local field package `F` and its topological data `T`.
The argument follows the surjectivity proof of Theorem 6.1(c) in §6.7 and
uses the empty datum convention of §6.5.
[Zelevinsky (1980), pp. 188–190](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/)

For a fixed irreducible representation, `segmentSocleProductEmbedding` supplies a product
datum of the same rank into which it embeds. `adjacentUnlinkedSegmentSocleSwap`
uses `unlinkedSegmentSocleProductIrreducible` to give an isomorphism of the two product
orders for an unlinked adjacent pair. The isomorphism transports the
embedding. `linkedSegmentSocleEmbeddingReduction` supplies an embedding after
the transposition of a preceding pair or after its union–intersection
replacement.

`HasUnlinkedSocleEmbeddingSwaps.exists_ordered` uses both local rules
to minimize the positional precedence inversions over the lists of such
data. Freeness of integral cuspidal twists, proved by
`cuspidalIntegralTwistFreeness`, excludes precedence cycles. Thus an
inversion can be made adjacent by unlinked swaps and then removed with a
strict decrease of the count. The resulting datum has no preceding pair
from left to right.

`orderedSegmentProductSocle` gives the strong socle of the ordered
product, which identifies the embedded
irreducible representation by the uniqueness of its image. The witness
multisegment is the multiset enumerated by the datum. Its degree is the
original rank by `SegmentProductDatum.multisegment_degree`. The rank-zero
embedding uses the empty datum, whose list has zero inversions.

The registered source `zelevinsky-1980-induced-ii` has PDF SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
