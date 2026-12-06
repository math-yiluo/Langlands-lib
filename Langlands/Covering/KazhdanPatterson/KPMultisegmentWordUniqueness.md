# Sorted segment words determine the segments of a common socle

The setting is that of `KPMultisegmentWordRecognition`. For each rank \(s\), the cover \(\widetilde{\mathrm{GL}}_s\) is given by the cocycle `(K s).pointwiseMul (determinantTwist H c)` with values in the \(n\)-th roots of unity, local splitting `D s`, faithful coefficient character `ε` and `hn : (n : F) ≠ 0`. A weak class (`KPWeakClass`) is a weak equivalence class of irreducible genuine representations of one of these covers, tagged by its rank. The word of a cuspidal segment \(\Delta = [\rho\nu_\rho^{a}, \rho\nu_\rho^{b}]\) (`KPCuspidalSegment.weakWord`) is the list of the weak classes of its members \(\rho\nu_\rho^{a}, \dots, \rho\nu_\rho^{b}\). The segment words of an ordering \(d\) (`KPMultisegmentOrdering.segmentWords`) are the words of its segments in the order of \(d\).

The module completes the uniqueness argument of Mínguez and Sécherre (*Représentations banales de \(\mathrm{GL}_m(D)\)*, Compos. Math. 149 (2013), §5.5, printed p. 692) for these covers, in the case of one cuspidal rank. Kaplan, Lapid and Zou (*Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Theorem 7.5) use the same route. The weak classes are ordered so that every segment word is strictly increasing. Reorder the segments of a multisegment so that the words decrease lexicographically; such an ordering is allowed. If an irreducible representation embeds in the products of segment socles along two such sorted orderings, the recognition step makes each concatenated word an interleaving of the other ordering's words. A combinatorial lemma then gives equal lists of words, and equal words give weakly equivalent multisegments.

The conclusion fails for unsorted orderings. With \(b = \nu_\rho a\), the concatenation \(a\,b\) of the words of the ordering \(([a], [b])\) is an interleaving of the single word \(a\,b\) of \([a, b]\), and conversely, although the multisegments differ.

Throughout, \(a \in F^\times\) is a unit with \(|a| < 1\) for the normalized absolute value (`LocalField.residueNormalizedAbsoluteValue`); for instance a uniformizer (`exists_scalar_abs_lt_one`).

## Definitions

- `KPWeakClass.scalarNorm a x`: the norm of the scalar by which the lift `scalarPowerLift` of \(a^n I\) acts on a chosen representative (`Quotient.out`) of the weak class \(x\) (`scalarPowerClassValue`). For the class of a member of a segment, `KPCuspidalSegment.scalarNorm_memberWeakClass` identifies it with the norm of the scalar on the member itself.
- `KPWeakClass.orderKey a x`: the pair \((-\)`scalarNorm a x`\(,\ \)`embeddingToCardinal x`\()\) in the lexicographic product \(\mathbb{R} \times_{\mathrm{lex}} \mathrm{Cardinal}\). The second coordinate is an arbitrary injective label, so the key is injective (`KPWeakClass.orderKey_injective`).
- `KPWeakClass.linearOrder a`: the linear order on weak classes pulled back along `orderKey a`. Classes with larger scalar norm come first.
- `KPMultisegmentOrdering.IsWordSorted a d`: for the order `linearOrder a` and the induced lexicographic order on lists, the segment words of \(d\) decrease weakly (`List.Pairwise (· ≥ ·)`).

## Statements

- `KPCuspidalSegment.scalarNorm_memberWeakClass`: the scalar norm of the weak class of the \(i\)-th member of \(\Delta\) is the norm of the scalar value on the class `memberClass Δ i` of that member.
- `KPCuspidalSegment.memberWeakClass_lt`: for \(i < j\), the weak class of the \(i\)-th member of \(\Delta\) is smaller than that of the \(j\)-th member.
- `KPCuspidalSegment.weakWord_pairwise_lt`: the word of a segment is strictly increasing.
- `KPCuspidalSegment.weakWord_ne_nil` and `weakWord_head`: the word of a segment is nonempty, and its first letter is the class of the member at index \(0\).
- `KPCuspidalSegment.weakWord_lt_of_weaklyPrecedes`: suppose the reducibility exponent of a segment is determined by the weak class of its base (hypothesis `hExp`). If \(\Delta\) weakly precedes \(\Delta'\), then the word of \(\Delta\) is lexicographically smaller than the word of \(\Delta'\).
- `KPCuspidalSegment.weakLabel_eq_of_weakWord_eq`: segments with equal words have equal labels `weakLabel` (number of members and tagged weak class of the first member).
- `KPMultisegmentOrdering.nil_not_mem_segmentWords`: no segment word of an ordering is empty.
- `KPMultisegmentOrdering.map_weakLabel_eq_of_segmentWords_eq`: orderings with equal lists of segment words have equal multisets of segment labels.
- `KPMultisegmentOrdering.exists_isWordSorted`: under `hExp`, every ordering \(d\) of rank \(r\) has a reordering \(d'\) of rank \(r\) with the same multisegment that is allowed (`IsPrecedenceOrdered`) and sorted (`IsWordSorted a`).
- `KPMultisegmentOrdering.segmentWords_eq_of_injective`: assume the hypotheses of `segmentWords_flatten_isWordInterleaving_of_injective` (module `KPMultisegmentWordRecognition`). These are `KPTensorFactorsFor`, skew-symmetry of \(H\), the elements \(x\) with \(H(x, \cdot) = 1\) being the \(n\)-th powers, the cocycles restricting to `torusPairing H c` on diagonal matrices, and comparisons `hmap` with trivial cochains. Let \(d\) and \(d'\) be orderings of rank \(N d_0\), sorted for `linearOrder a`, whose segments all have cuspidal rank \(d_0 > 0\), with \(N > 0\). Suppose `d.IsSocleProduct ω P` and `d'.IsSocleProduct ω' P'`, and let \(\pi\) be an irreducible genuine representation with injective morphisms \(\pi \to P\) and \(\pi \to P'\). Then `d.segmentWords = d'.segmentWords`.
- `KPMultisegmentOrdering.isWeaklyEquivalent_of_injective`: under the same hypotheses together with `hExp`, the multisegments of \(d\) and \(d'\) are weakly equivalent (`KPMultisegment.IsWeaklyEquivalent`).

## Proof

**`scalarNorm_memberWeakClass`.** The chosen representative is weakly equivalent to the member (`Quotient.mk_out`). Weakly equivalent irreducibles have the same scalar value (`scalarPowerClassValue_eq_of_weakEquivalence`).

**`memberWeakClass_lt` and `weakWord_pairwise_lt`.** The scalar norm on the members of a segment is strictly decreasing in the index (`KPCuspidalSegment.memberScalarNorm_strictAnti`, module `KPMultisegmentPrecedenceOrder`). So the first coordinates of the keys strictly increase. The word is strictly increasing by `List.pairwise_ofFn`.

**`weakWord_lt_of_weaklyPrecedes`.** By `segmentFirstMemberNorm_lt_of_weaklyPrecedes`, the scalar norm of the first member of \(\Delta'\) is smaller than that of \(\Delta\). So the first letter of the word of \(\Delta\) is smaller, and the words compare lexicographically by their first letters (`List.Lex.rel`).

**`weakLabel_eq_of_weakWord_eq` and `map_weakLabel_eq_of_segmentWords_eq`.** The length of a word is the number of members, and its first letter is the weak class `KPIndexedWeakClass.of` of the first member. Equal lists of words have equal lengths and equal entries, so the lists of labels agree.

**`exists_isWordSorted`.** Sort the list of segments of \(d\) by `List.mergeSort` for the total preorder "the word of the second is at most the word of the first". The sorted list is a permutation, so the multisegment and the total degree are unchanged. Its words decrease (`List.pairwise_mergeSort'`). If a segment weakly preceded a later one, its word would be smaller by `weakWord_lt_of_weaklyPrecedes`, contradicting sortedness. Hence the sorted ordering is allowed.

**`segmentWords_eq_of_injective`.** By `segmentWords_flatten_isWordInterleaving_of_injective`, applied in both directions, the concatenation of the words of each ordering is an interleaving of the words of the other. The words are nonempty, strictly increasing, and sorted. `Langlands.Combinatorics.eq_of_mutual_interleavings` (module `IncreasingWordsInterleaving`) gives equal lists of words.

**`isWeaklyEquivalent_of_injective`.** Combine `segmentWords_eq_of_injective`, `map_weakLabel_eq_of_segmentWords_eq` and `KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq`.
