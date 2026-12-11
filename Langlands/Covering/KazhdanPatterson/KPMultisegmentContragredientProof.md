# Contragredients of Zelevinsky and Langlands constituents

`kpMultisegmentContragredient` proves `KPMultisegmentContragredientStatement`,
the contragredient identities of Theorem 7.5 of Kaplan, Lapid and Zou for the
Hilbert-pairing family of Kazhdan–Patterson covers:
\[
  Z(\mathfrak m)_\omega^\vee \simeq Z(\mathfrak m^\vee)_{\omega^{-1}},
  \qquad
  L(\mathfrak m)_\omega^\vee \simeq L(\mathfrak m^\vee)_{\omega^{-1}} .
\]
For each degree `r` it applies `kpMultisegmentContragredientAtRank_hilbertFamily`.

## The theorem at a fixed degree

Degree zero is `kpMultisegmentContragredient_rank_zero`. In positive degree, let
`d` be a permitted enumeration (`d.IsPrecedenceOrdered`) and
`dv := d.contragredientReverse`: the dual segments in reverse order. It realizes
the contragredient multisegment and is permitted by
`IsPrecedenceOrdered.contragredientReverse`, using uniqueness of reducibility
exponents at `ε.inverse`. For every permitted realization `d'` of the
contragredient multisegment, `isCompatible_iff_of_isContragredient` gives
`d.IsCompatible ω ↔ d'.IsCompatible ω⁻¹`.

For a Zelevinsky constituent `d.IsZelevinskySocle ω Z`, the socle product gives
`d.IsCompatible ω` (`IsSocleProduct.isCompatible`).
`exists_isWordSorted_contragredientReverse` reorders `d` into a permitted `d₁`
with the same multisegment whose reversed dual enumeration is sorted by segment
words. Compatibility passes to `d₁` by weak equivalence, and
`IsZelevinskySocle.of_sameSegments` moves `Z` to `d₁`. The Zelevinsky half below
gives `d₁.contragredientReverse.IsZelevinskySocle ω⁻¹ Z.contragredient`, and
`of_sameSegments` at `ε.inverse` moves it to `d'`: the multisegments of
`d₁.contragredientReverse` and `d'` have the same supports. Langlands
constituents are treated in the same way with
`KPMultisegmentOrdering.exists_isDualHeadWordSorted`,
`IsCosocleProduct.isCompatible` and `IsLanglandsHead.of_sameSegments`.

The hypotheses of the two halves are supplied by the Hilbert-pairing family:
the classification `kpMultisegmentClassification` at `ε` and `ε.inverse`, the
segment identities `kpSegmentContragredientStatement_of_socleHead
kpSegmentSocleHead` at `ε` and `ε.inverse`, `kpHilbertFamily_exponent_eq`,
`kpHilbertFamily_reducibilityExponentUnique`, `kpTensorFactorsFor_of_kp` at
`ε.inverse` and `ε.inverse.inverse`, `kpHeadIsReversedSocle_hilbertFamily`,
and the pairing and cocycle facts `kpHilbertPairing_skew`,
`kpHilbertPairing_radical`, `kpHilbertFamily_diag` and
`kpHilbertFamilyBlockMapData`. An element \(a\in F^\times\) with
\(|a|<1\) fixes the order on weak classes (`exists_scalar_abs_lt_one`).

## The Zelevinsky half

`IsZelevinskySocle.contragredientReverse_of_isWordSorted` assumes that
`dv := d.contragredientReverse` is sorted by segment words for
`KPWeakClass.linearOrder a` at `ε.inverse`, and that `Z` is the Zelevinsky
constituent of `d` at `ω`, the irreducible socle of a product `Q`.

1. By the segment identities, `Q.contragredient` is the product of the dual
   segment socles along `d.contragredient` at `ω⁻¹`, and `Q` is admissible
   (`IsSocleProduct.contragredient_of_pos`). Dualizing the irreducible socle
   gives an irreducible head `Q.contragredient ↠ Z.contragredient`. Hence
   `Z.contragredient` is irreducible and has central character `ω⁻¹`.
2. The exhaustion clause of the classification at `ε.inverse` realizes
   `Z.contragredient` as the Zelevinsky constituent of some enumeration. Sorting
   it by segment words (`exists_isWordSorted`) gives a permitted `f`, compatible
   with `ω⁻¹`, and an embedding of `Z.contragredient` in a product `P` along `f`.
3. The composite `Q.contragredient ↠ Z.contragredient ↪ P` is nonzero, so
   `segmentWords_interleave_of_ne_zero_map` at `ε.inverse` shows that the
   concatenated words of `f` interleave the words of `d.contragredient`, hence
   those of `dv`.
4. Dualizing once more, `P.contragredient ↠ Z.contragredient.contragredient ↪
   Q.contragredient.contragredient` is nonzero; both ends are products at
   `ε.inverse.inverse`, along `f.contragredient` and
   `d.contragredient.contragredient`. The same theorem gives an interleaving of
   their words. `segmentWords_contragredient` writes each word as the reversed
   image under `KPWeakClass.contragredient`. The list identity
   `flatten_map_reverse_map`, `IsWordInterleaving.of_reverse` and
   `IsWordInterleaving.of_map` with `KPWeakClass.contragredient_injective`
   then show that the concatenated words of `dv` interleave the words of `f`.
5. Both word lists are sorted and consist of nonempty strictly increasing
   words, so `eq_of_mutual_interleavings` gives
   `dv.segmentWords = f.segmentWords`. Equal words give equal multisets of weak
   labels and weak equivalence of the multisegments.
6. Hence `dv` is compatible with `ω⁻¹`. The classification gives a product
   along `dv` and its irreducible socle `Z₁`. The isomorphism clause, applied to
   the realizations along `dv` and `f`, gives `Z₁ ≅ Z.contragredient`, so
   `Z.contragredient` is the Zelevinsky constituent of `dv` at `ω⁻¹`.

The second interleaving in step 4 is obtained at `ε.inverse.inverse`, which is
definitionally equal to `ε`. Reversal of the word lists and injectivity of
`KPWeakClass.contragredient` express this interleaving in the weak classes for
`ε.inverse`, where step 5 compares it with the interleaving of step 3.

## The Langlands half

`IsLanglandsHead.contragredientReverse_of_isDualHeadWordSorted` assumes
`d.IsDualHeadWordSorted a`: the decreasing words of `d.contragredient`
decrease for the order opposite to `KPWeakClass.linearOrder a`. The steps
mirror the Zelevinsky half with heads and socles exchanged.

- Dualizing the irreducible head `Q ↠ L` of the cosocle product `Q` gives an
  irreducible socle `L.contragredient ↪ Q.contragredient`. Hence
  `L.contragredient` is irreducible with central character `ω⁻¹`.
- Exhaustion realizes `L.contragredient` as the irreducible head of a product
  `P` along an enumeration `f`. The private lemma `exists_headWordAscending`
  reorders `f` so that its decreasing words increase in the opposite order. It
  uses that if \(\Delta\) weakly precedes \(\Xi\), the decreasing word of \(\Xi\)
  is smaller there, by comparison of last-member norms
  (`segmentLastMemberNorm_lt_of_weaklyPrecedes`).
- The nonzero composite `P ↠ L.contragredient ↪ Q.contragredient` and
  `headSegmentWords_interleave_of_ne_zero_map` show that the concatenated
  decreasing words of `d.contragredient` interleave those of `f`, hence the
  reversed list of those of `f`.
- The double dual gives a nonzero map
  `Q.contragredient.contragredient ↠ L.contragredient.contragredient ↪
  P.contragredient`. Translating back as before shows that the concatenation of
  the reversed list of decreasing words of `f` interleaves the decreasing words
  of `d.contragredient`.
- `eq_of_mutual_interleavings` in the opposite order gives
  `d.contragredient.headSegmentWords = f.headSegmentWords.reverse`, so
  `dv.headSegmentWords = f.headSegmentWords`. Since decreasing words are reversed
  segment words (`headSegmentWords_eq_map_reverse`), the segment words agree.
  The conclusion follows as in the Zelevinsky half.

## Auxiliary results

`ofHom_comp_ne_zero` shows that a surjection onto an irreducible
representation followed by an injection is a nonzero morphism of smooth
representations. `oppositeClassOrder` is the order on weak classes opposite to
`KPWeakClass.linearOrder a`, for which decreasing words increase.

## Source

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean local
field*, Represent. Theory 27 (2023), 1041–1087, state the formulas in Theorem 7.5
(p. 1084), after defining the dual multisegment (p. 1083); Proposition 7.2
(p. 1082) gives them for segments. In their note on the proof of Theorem 7.5
(p. 1084) they say that the first two parts of the theorem are proved as in
Mínguez and Sécherre, §5.2 and §5.3, and that the proof of the uniqueness and
exhaustion parts follows §§5.5–5.7 of the same paper. They omit the details and
cite no separate argument for the contragredient formulas. The analogous duality
for banal multisegments over a division algebra is Mínguez and Sécherre, §5.4,
Proposition 5.10 (p. 691), which is proved from Remark 5.9 by comparing the
socle of the ordered product with the cosocle of the product in reversed order.
The Lean proof identifies
the dual constituent through the exhaustion and isomorphism clauses of the
classification, and compares Jacquet module words along the two maps obtained
by dualizing once and twice.
[Kaplan–Lapid–Zou](https://doi.org/10.1090/ert/659),
[Mínguez–Sécherre](https://doi.org/10.1112/S0010437X12000590)
