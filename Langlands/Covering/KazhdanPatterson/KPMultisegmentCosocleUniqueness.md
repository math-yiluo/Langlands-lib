# Uniqueness of Langlands multisegments

`kpLanglandsHeadDeterminesWeakClass_hilbertFamily` proves that two
positive-rank Langlands heads in the Hilbert-pairing family have weakly
equivalent multisegments if their genuine representations are isomorphic.
It assumes the segment socle and head theorem, associativity, the one-block
product theorem, irreducible product commutation, and the two-segment
product theorem. The cuspidal ranks of the segments can vary.

## Sorting the dual head words

Fix \(a\in F^\times\) of residue-normalized absolute value less than \(1\).
The head word of a segment lists the weak classes of its members in
decreasing member index. `IsDualHeadWordSorted a d` says that the head words
of the dual segments decrease lexicographically in the order of the
enumeration \(d\), using the reverse of `KPWeakClass.linearOrder a` to
compare letters.

`KPMultisegmentOrdering.exists_isDualHeadWordSorted` sorts the original
segments by this rule. The permutation preserves the multisegment and
degree. Under uniqueness of the original reducibility exponents and
equality of dual exponents for weakly equivalent bases, a weak precedence
relation reverses under duality. The comparison of last-member norms for
the dual pair then puts the word of the original preceding segment
strictly below the word of the other segment. This rules out weak
precedence from an earlier segment to a later one in the sorted list, so
the resulting enumeration is allowed.

## Comparing two heads

`exists_dualHeadWordSorted_embedding_of_isLanglandsHead` transports the
original head to the product along a sorted allowed enumeration.
Compatibility of the product with the central character passes to this
enumeration by weak equivalence, and enumeration independence identifies
the two products at the same character. The segment contragredient
formulas identify the smooth dual of the sorted product with the product
of the dual segment heads at the inverse central character. The product
is admissible, so dualizing its irreducible head gives an irreducible
subrepresentation of the dual product.

For two isomorphic heads, the dual of the isomorphism gives a common
irreducible subrepresentation of the two dual products.
`dualHeadSegmentWords_eq_of_common_subrepresentation` uses the
reversed-segment head formula and the hypotheses of mixed-rank head word
recognition. These require tensor factor recovery, skew-symmetry of the
pairing, its radical being the \(n\)-th powers, the torus cocycle formula,
and block comparisons with identity cochain. Recognition gives a word
interleaving in each direction. The individual words are nonempty and
strictly increasing in the reversed order on letters, so
`eq_of_mutual_interleavings` identifies the two sorted lists of words.

The length and last letter of each dual head word give the dual weak
label, consisting of the length and the first ascending member class.
Equality of the dual labels gives weak equivalence of the dual segments.
`KPCuspidalSegment.isWeaklyEquivalent_of_contragredient` reflects this
equivalence using uniqueness of the dual and bidual exponents. The
original labels therefore agree at every position, giving equality of
their multisets and weak equivalence of the original multisegments.

Kaplan, Lapid and Zou, Theorem 7.5, p. 1084, refer to Mínguez and Secherre,
§§5.5–5.6, for uniqueness. The Lean proof uses smooth duality to compare
head products through their irreducible subrepresentations and encodes
the Jacquet constituent comparison by word interleaving.
[Kaplan–Lapid–Zou](https://doi.org/10.1090/ert/659), [Mínguez–Secherre](https://doi.org/10.1112/S0010437X12000590)
