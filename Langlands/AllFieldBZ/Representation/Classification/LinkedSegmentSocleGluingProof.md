# The linked two-step filtration of the forward product

`linkedSegmentSocleGluing F T` proves `LinkedSegmentSocleGluingStatement F T`
for every nonarchimedean local field package `F` and topological data `T`, at
arbitrary universe levels `uF` and `uV`. It applies the transfer theorem
`linkedSegmentSocleGluing_of_reverseProductStructure` to
`linkedSegmentSocleReverseProductStructure F T`, which the module
`LinkedSegmentSocleReverseProductStructureProof` proves.

## The transfer

`linkedSegmentSocleGluing_of_reverseProductStructure` derives the forward
statement from `LinkedSegmentSocleReverseProductStructure` at fixed `F` and `T`.
Let `σ` be the transposition of the two slots. In `d.permute σ` the second
segment precedes the first. The reverse-product structure applies to these
permuted socles. It provides a length-two composition series of the reverse
product whose top quotient is equivalent to the product of the union and the
optional intersection. `Segment.IsUnionIntersectionReplacement.symm`, from
`SegmentPrecedenceTruncation`, turns the replacement relation of the permuted
pair into the relation for the original order.

The rank of `d` is positive because the two segment degrees are positive.
`sameFactors_swap_two`, from `AdjacentUnlinkedSegmentSocleSwap`, then gives
equality of Jordan–Hölder factors with multiplicities for the two orders. The
field-independent `Langlands.LinkedSegmentSocleGluingProof.exists_lengthTwo_transfer`
uses Jordan–Hölder comparison to match the two graded factors of a length-two
filtration of the forward product with the two graded factors of the reverse
filtration, at distinct positions. The equivalence for the factor matching the
top quotient composes with the reverse-product equivalence to the
union–intersection product. The equivalence for the other factor composes with
the inclusion supplied by
`Langlands.LinkedSegmentSocleGluingProof.exists_injective_gradedRepresentation_zero`,
which is induced by the inclusion of the bottom nonzero step of the reverse
filtration into the reverse product. The statement does not specify which of
the two positions carries the union–intersection product, and the proof leaves
it existential.

## Source

The two-step transfer is the gluing argument in Zelevinsky's §6.7, printed
p. 190. It uses the reverse filtration of Proposition 4.6, printed pp. 185–186,
and the constituent comparison of Theorem 1.9, printed p. 174. Literature ID
`zelevinsky-1980-induced-ii`, SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
[Zelevinsky (1980)](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/)
