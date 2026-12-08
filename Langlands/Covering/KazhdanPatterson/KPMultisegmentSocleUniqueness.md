# Uniqueness of Zelevinsky multisegments

`KPMultisegmentOrdering.HasWordSortedSocleProductEmbedding d a ω X`
means that `X` embeds into a product of segment socles at central character
`ω` for an allowed enumeration of the same multisegment. The segment words
of this enumeration decrease lexicographically in the weak-class order
attached to `a`.

For products of segment socles at positive rank,
`segmentWords_eq_of_common_subrepresentation` uses the tensor-factor
property, the pairing and diagonal identities, and comparison maps with
trivial cochains. If the two enumerations are word-sorted for an `a` of
absolute value less than one and the products have a common irreducible
subrepresentation, recognition of the Jacquet words gives an interleaving
in each direction. Every segment word is nonempty and strictly increasing,
so mutual interleaving of the lexicographically decreasing families gives
equality of their lists of words.

For the Hilbert-pairing family, the segment socle and head, product
associativity, one-block product, irreducible product commutation, and
two-segment product statements give the sorted embedding for a
Zelevinsky socle. The proof sorts the segments, transports compatibility
to the sorted enumeration, and uses the isomorphism of products for
allowed enumerations to transport the socle embedding.
`kpZelevinskySocleDeterminesWeakClass_hilbertFamily` uses these embeddings
to make a pair of isomorphic Zelevinsky socles a common subrepresentation
of the sorted products. Equality of segment words gives equality of the
multisets of weak segment labels, hence weak equivalence of the original
multisegments. This applies to every positive ambient rank, including
multisegments with different cuspidal ranks among their segments.

Kaplan–Lapid–Zou, Theorem 7.5, p. 1084, refer to Mínguez–Sécherre,
§§5.5–5.6, for uniqueness. The Lean proof expresses their comparison of
Jacquet constituents through mutual interleaving of the weak member
words.
[Kaplan–Lapid–Zou](https://doi.org/10.1090/ert/659), [Mínguez–Sécherre](https://doi.org/10.1112/S0010437X12000590)
