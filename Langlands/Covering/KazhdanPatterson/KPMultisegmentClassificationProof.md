# Genuine multisegment classification

`kpMultisegmentClassification` proves `KPMultisegmentClassificationStatement`
for the Hilbert-pairing family of Kazhdan–Patterson covers. It applies
`kpMultisegmentClassification_of_twoSegmentProduct_of_unlinked` to
`kpTwoSegmentProduct` and `kpUnlinkedProductIrreducibility`, which supply
the two-segment product formulas and irreducibility of products of
pairwise weakly unlinked segments.

The proof uses `kpMultisegmentClassificationStatement_of_remainder` with
the segment socle and head theorem, product associativity, the one-block
product theorem, and irreducible product commutation. The reduction gives
an allowed enumeration of every multisegment. At positive rank it gives
compatibility of central characters, existence and enumeration
independence of the two products, and the isomorphism and weak-equivalence
criteria from the distinguished constituent results. Rank zero uses
`kpMultisegmentClassificationAtRank_zero`, which treats the empty-shape
product.

The positive-rank remainder combines three pairs of results.

- `kpMultisegmentSocleMultiplicityOneAtRank_hilbertFamily` and
  `kpMultisegmentCosocleMultiplicityOneAtRank_hilbertFamily` give the
  distinguished irreducible constituents with their central characters
  and Jordan–Hölder multiplicity one.
- `kpZelevinskySocleDeterminesWeakClass_hilbertFamily` and
  `kpLanglandsHeadDeterminesWeakClass_hilbertFamily` give weak equivalence
  of multisegments for isomorphic realizations.
- `kpZelevinskySocleExhausts_hilbertFamily` and
  `kpLanglandsHeadExhausts_hilbertFamily` realize every genuine irreducible
  at its central character. These use product constituent recovery in
  addition to product multiplicity one.

The classification is Theorem 7.5 (p. 1084) of Kaplan, Lapid and Zou,
*Classification of irreducible representations of metaplectic covers of
the general linear group over a non-archimedean local field*. The
two-segment input is their Proposition 7.4 (p. 1083).
[Kaplan–Lapid–Zou](https://doi.org/10.1090/ert/659)
