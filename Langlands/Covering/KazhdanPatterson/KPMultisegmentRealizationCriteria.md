# The isomorphism and weak-class criteria for realizations of multisegments

Kaplan, Lapid and Zou, Theorem 7.5 (printed p. 1084), classify the genuine irreducible representations of Kazhdan–Patterson covers of \(\mathrm{GL}_r\) by multisegments \(m\) and central characters \(\omega\). Part of it is a pair of criteria for the representations \(Z(m)_\omega\), and the same pair for \(L(m)_\omega\):

- \(Z(m)_\omega \cong Z(m')_{\omega'}\) if and only if \(m\) and \(m'\) are weakly equivalent and \(\omega = \omega'\);
- \(Z(m)_\omega\) and \(Z(m')_{\omega'}\) are weakly equivalent if and only if \(m\) and \(m'\) are weakly equivalent.

In the Library, `d.IsZelevinskySocle ω X` says that \(X\) realizes \(Z(m)_\omega\) along an allowed ordering \(d\) of \(m\), and `d.IsLanglandsHead ω X` says that \(X\) realizes \(L(m)_\omega\). Two genuine representations are weakly equivalent (`IsKPWeaklyEquivalent`) when one becomes isomorphic to the other after a twist by \(\chi \circ \det\) for a character \(\chi\) of \(F^\times\) with \(\chi^n = 1\) (`kpDeterminantTwist`).

For the Hilbert-pairing family, this module proves every implication of these criteria except one: the passage from \(X \cong X'\) to weak equivalence of the multisegments. The module names that missing implication by a definition and derives both criteria from it.

## Definition

- `KPRealizationDeterminesWeakClass R`, for a realization predicate `R d ω X` on orderings \(d\) of rank \(r\), central characters \(\omega\) and genuine representations \(X\) of the cover of rank \(r\): whenever `R d ω X`, `R d' ω' X'` and \(X \cong X'\), the multisegments of \(d\) and \(d'\) are weakly equivalent (`KPMultisegment.IsWeaklyEquivalent`). For `R` given by `IsZelevinskySocle` or `IsLanglandsHead`, this is the implication from isomorphism to weak equivalence of multisegments in Theorem 7.5. The definition is internal to the Library. It isolates that implication as a hypothesis of the criteria theorems below.

## Statements

The setting is that of `KPMultisegmentEnumerationClause`. Let \(\zeta\) be a primitive \(n\)-th root of unity in \(F\), and let \(H\) be the Hilbert norm residue pairing or its inverse. For each rank \(s\), the cover \(\widetilde{\mathrm{GL}}_s\) is given by the cocycle `(steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c)`, with local splitting `D s` and faithful coefficient character `ε`. All four theorems assume the following Library statements, which this module takes as hypotheses and does not prove:

- `KPSegmentSocleHeadStatement`, which gives the segment representations;
- `KPProductAssociativityStatement`, `KPOneBlockProductStatement`, `KPIrreducibleProductCommutationStatement` and `KPTwoSegmentProductStatement`, which make the products independent of the allowed enumeration.

- `KPMultisegmentOrdering.isKPWeaklyEquivalent_of_isZelevinskySocle_hilbertFamily`: let \(d\) and \(d'\) be orderings of rank \(r\), and suppose `d.IsZelevinskySocle ω X` and `d'.IsZelevinskySocle ω' X'`, with possibly different \(\omega\) and \(\omega'\). If `d.multisegment.IsWeaklyEquivalent d'.multisegment`, then \(X\) and \(X'\) are weakly equivalent.
- `KPMultisegmentOrdering.isKPWeaklyEquivalent_of_isLanglandsHead_hilbertFamily`: the same for `IsLanglandsHead`.
- `KPMultisegmentOrdering.isZelevinskySocle_criteria_hilbertFamily`: assume in addition `KPRealizationDeterminesWeakClass` for `IsZelevinskySocle` in rank \(r\). If `d.IsZelevinskySocle ω X` and `d'.IsZelevinskySocle ω' X'`, then \(X \cong X'\) if and only if the multisegments of \(d\) and \(d'\) are weakly equivalent and \(\omega = \omega'\). Also, \(X\) and \(X'\) are weakly equivalent if and only if the multisegments are weakly equivalent. These two equivalences make up the first clause of the predicate `Classifies` in `KPMultisegmentClassificationAtRank` for `IsZelevinskySocle`.
- `KPMultisegmentOrdering.isLanglandsHead_criteria_hilbertFamily`: the same for `IsLanglandsHead`.

## Proofs

**Weak equivalence of realizations.** Rank zero is covered by the Library's classification in rank zero, `kpMultisegmentClassificationAtRank_zero`. The weak-class criterion of its `Classifies` clause for `IsZelevinskySocle` (respectively `IsLanglandsHead`) gives the conclusion directly. In positive rank, the socle product (respectively cosocle product) underlying each realization makes its ordering compatible with its central character (`IsSocleProduct.isCompatible`, `IsCosocleProduct.isCompatible`). The multisegments are weakly equivalent, so `exists_detTwist_of_weakEquivalence_hilbertFamily` gives a character \(\chi\) of \(F^\times\) with \(\chi^n = 1\) that carries \(\omega\) to \(\omega'\) (`kpDeterminantTwistedCentralCharacter ω χ = ω'`). The twist of \(X\) by \(\chi \circ \det\) realizes the same ordering \(d\) at \(\omega'\) (`IsZelevinskySocle.detTwist`, `IsLanglandsHead.detTwist`). It therefore realizes \(Z(m)_{\omega'}\) (respectively \(L(m)_{\omega'}\)). This and \(X'\) are realizations at the same character of weakly equivalent multisegments. By `nonempty_iso_of_isZelevinskySocle_of_isWeaklyEquivalent_hilbertFamily` (respectively `nonempty_iso_of_isLanglandsHead_of_isWeaklyEquivalent_hilbertFamily`) they are isomorphic. The character \(\chi\) and this isomorphism witness the weak equivalence.

**The criteria.** Suppose \(X \cong X'\). The hypothesis `KPRealizationDeterminesWeakClass` gives weak equivalence of the multisegments. Equality of the central characters follows from `IsZelevinskySocle.centralCharacter_eq_of_iso` (respectively `IsLanglandsHead.centralCharacter_eq_of_iso`), since an irreducible representation has only one central character. Conversely, if the multisegments are weakly equivalent and \(\omega = \omega'\), the weak-invariance theorem cited above gives \(X \cong X'\). Next, suppose \(X\) and \(X'\) are weakly equivalent, by a character \(\chi\) and an isomorphism of the twist of \(X\) with \(X'\). The twist realizes \(d\) at the twisted character, as above. Applying the hypothesis to it and \(X'\) gives weak equivalence of the multisegments. The converse is the theorem on weak equivalence of realizations.
