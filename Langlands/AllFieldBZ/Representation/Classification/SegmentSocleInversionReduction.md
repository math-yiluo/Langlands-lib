# Inversion reduction on actual products of segment socles

`SocleEmbeddingList π` requires an actual product datum of the rank of `π`
whose indexed segments enumerate the given list and whose induced product
admits an irreducible embedding of `π`. Each step supplies a witness with
actual segment socle blocks and an embedding.

A list decomposition into a prefix, two neighbors and a suffix determines
the adjacent indices in the datum. The lemmas in `SegmentProductDatum`
identify their two segments and calculate the list of the permuted datum.
`HasUnlinkedSocleEmbeddingSwaps.hasLocalSegmentReductions` transfers the
unlinked swap and `LinkedSegmentSocleEmbeddingReductionStatement` to these
lists. For the union–intersection replacement, the `take` and `drop` equalities
identify the prefix and suffix in the output of the indexed rule.

`HasUnlinkedSocleEmbeddingSwaps.exists_ordered` applies list inversion
minimization and converts nonprecedence of positions back to the indexed
order. `SegmentProductDatum.HasSocleEmbedding.isZelevinskySocle_of_exists`
then uses the general `IsIrreducibleSocle.of_subrepresentation` lemma to turn the
irreducible embedding into a strong socle once the ordered product has one.
This implements the representation and list comparison in §6.7, printed
p. 190. [Zelevinsky (1980)](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/)
