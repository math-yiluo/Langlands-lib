# Isomorphic Zelevinsky socles of one cuspidal rank have weakly equivalent multisegments

The setting is the Hilbert-pairing family of `KPMultisegmentEnumerationClause`. Let \(\zeta\) be a primitive \(n\)-th root of unity in \(F\), and let \(H\) be the Hilbert norm residue pairing or its inverse. For each rank \(s\), the cover \(\widetilde{\mathrm{GL}}_s\) is given by the cocycle `(steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c)`, with local splitting `D s` and faithful coefficient character `ε`. For an ordering \(d\) of a multisegment \(m\) and a central character \(\omega\), `d.IsZelevinskySocle ω X` says that \(d\) is allowed and \(X\) is the irreducible socle of a product `d.IsSocleProduct ω P` of the representations \(Z(\Delta_i)\). This is a realization of \(Z(m)_\omega\) (Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Theorem 7.5).

The module proves one direction of the isomorphism criterion of Theorem 7.5 for multisegments whose segments all have one cuspidal rank: isomorphic realizations have weakly equivalent multisegments. The proof follows the uniqueness argument of Mínguez and Sécherre (*Représentations banales de \(\mathrm{GL}_m(D)\)*, Compos. Math. 149 (2013), §5.5, printed p. 692) as carried out in `KPMultisegmentWordUniqueness`. It assumes the following Library statements, which are not proved here:

- `KPSegmentSocleHeadStatement`, giving existence of the segment representations and hence of the products;
- `KPProductAssociativityStatement`, `KPOneBlockProductStatement`, `KPIrreducibleProductCommutationStatement` and `KPTwoSegmentProductStatement`, giving independence of the products from the allowed enumeration (`products_iso_of_sameSegments_hilbertFamily_of_statements`).

## Definition

- `KPMultisegmentOrdering.HasUniformCuspidalRank d d₀`: every segment of the ordering \(d\) has cuspidal rank \(d_0\), that is, `(d.segments i).val.rank = d₀` for every index \(i\). It is stated for an arbitrary family of covers, as in `KPMultisegmentOrdering`. The uniqueness results of `KPMultisegmentJacquetWords`, `KPMultisegmentWordRecognition` and `KPMultisegmentWordUniqueness` take this hypothesis in unfolded form.

## Statements

- `KPMultisegmentOrdering.HasUniformCuspidalRank.of_multisegment_eq`: if two orderings have the same multisegment and the first has uniform cuspidal rank \(d_0\), so does the second. Each segment of the second ordering occurs among the segments of the first.
- `KPMultisegmentOrdering.exists_isWordSorted_injective_hilbertFamily`: assume the five statements above. Let \(a \in F^\times\) with \(|a| < 1\), and let \(d\) be an ordering of positive rank \(r\) whose segments all have cuspidal rank \(d_0\) (`d.HasUniformCuspidalRank d₀`). If `d.IsZelevinskySocle ω X`, there is an ordering \(d'\) of rank \(r\) with the same multisegment such that:
  - every segment of \(d'\) has cuspidal rank \(d_0\);
  - \(d'\) is sorted for the order of weak classes attached to \(a\) (`IsWordSorted a`);
  - some \(P\) with `d'.IsSocleProduct ω P` receives an injective morphism from \(X\).
- `KPMultisegmentOrdering.isWeaklyEquivalent_of_isZelevinskySocle_iso_hilbertFamily`: assume the five statements above. Let \(d\) and \(d'\) be orderings of rank \(N d_0\), with \(N > 0\) and \(d_0 > 0\), whose segments all have cuspidal rank \(d_0\) (`HasUniformCuspidalRank`). If `d.IsZelevinskySocle ω X`, `d'.IsZelevinskySocle ω' X'` and \(X \cong X'\), then `d.multisegment.IsWeaklyEquivalent d'.multisegment`.

## Proof

**`exists_isWordSorted_injective_hilbertFamily`.**

1. `KPMultisegmentOrdering.exists_isWordSorted` gives an allowed, sorted reordering \(d'\) with the same multisegment. Its exponent hypothesis comes from `kpHilbertFamily_exponent_eq`. Each segment of \(d'\) occurs in the multisegment of \(d\), so it has cuspidal rank \(d_0\) (`HasUniformCuspidalRank.of_multisegment_eq`).
2. The socle product \(Q\) along \(d\) makes \(d\) compatible with \(\omega\) (`IsSocleProduct.isCompatible`, with the block comparisons `kpHilbertFamily_blockComparison`). Equal multisegments are weakly equivalent (`KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq`), so \(d'\) is also compatible (`isCompatible_iff_of_weakEquivalence_hilbertFamily`).
3. `exists_socleProduct_hilbertFamily` gives a socle product \(P\) along \(d'\) at \(\omega\). The enumeration clause gives \(Q \cong P\).
4. The irreducible socle \(X\) embeds in \(Q\), so it embeds in \(P\) through the isomorphism.

**`isWeaklyEquivalent_of_isZelevinskySocle_iso_hilbertFamily`.**

1. Choose \(a\) with \(|a| < 1\) (`exists_scalar_abs_lt_one`). Apply the previous result to \(d\) and \(X\), and to \(d'\) and \(X'\). This gives sorted reorderings with socle products \(P\) and \(P'\), and embeddings \(X \hookrightarrow P\) and \(X' \hookrightarrow P'\).
2. Composing the isomorphism \(X \cong X'\) with the second embedding embeds \(X\) in \(P'\).
3. `KPMultisegmentOrdering.isWeaklyEquivalent_of_injective` applies to the reorderings. Its hypotheses are supplied as follows:
   - tensor factors: `kpTensorFactorsFor_of_kp`;
   - the pairing and torus identities: `kpHilbertPairing_skew`, `kpHilbertPairing_radical` and `kpHilbertFamily_diag`;
   - comparisons with identity cochain: `kpHilbertFamilyBlockMapData`;
   - the exponent hypothesis: `kpHilbertFamily_exponent_eq`.

   The reorderings have the multisegments of \(d\) and \(d'\).

The private helper `smoothRep_hom_injective_of_iso` records that the underlying map of an isomorphism of smooth representations is injective.
