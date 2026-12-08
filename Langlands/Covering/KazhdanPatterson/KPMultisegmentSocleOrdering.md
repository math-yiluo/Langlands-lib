# Ordering genuine segment socle products

`KPMultisegmentOrdering.IsSocleEmbeddingList` records that an ordered list
of segments can realize a product of segment socles at the specified
central character into which the given representation embeds.

The exchange and ordering theorems use the positive-rank Hilbert-pairing
family of `KPMultisegmentClassificationStatement`. The exchange assumes
`KPSegmentSocleHeadStatement`, `KPProductAssociativityStatement`,
`KPOneBlockProductStatement`, `KPTwoSegmentProductStatement`, and
`KPProductConstituentFactorsStatement`.

To exchange a weakly preceding adjacent pair, group the pair in one block
and leave the other segments in singleton blocks. The constituent factor
property expresses the embedding through an induction of irreducible
subquotients of these block products. An irreducible subquotient of a
singleton product embeds in it because the product is irreducible.
Apply the linked-pair exchange to the remaining block, then use induction
and associativity to pass from the modified block products back to a
product for the full list.

The ordering theorem also assumes `KPIrreducibleProductCommutationStatement`
and an existing embedding of the irreducible representation. The argument
in Mínguez–Sécherre §5.7 minimizes the number of inversions. The formal
argument first maximizes the sum of squared degrees to rule out the union and
intersection replacement. It then minimizes the number of inversions to rule
out reversal of a weakly preceding pair. Weakly unlinked adjacent pairs can be
interchanged by the product commutation property. With the negative of the
last-member norm as the ordering key, these moves yield a precedence-ordered
list for the same representation and character.

This is the adjacent replacement argument for the socle classification,
using the genuine tensor product and two-segment product properties.
[Kaplan–Lapid–Zou, Proposition 7.4 and Theorem 7.5](https://doi.org/10.1090/ert/659),
[Mínguez–Sécherre, §5.7, pp. 692–694](https://doi.org/10.1112/S0010437X12000590)
