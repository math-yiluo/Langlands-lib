# Reduction of the multisegment classification to its remaining assertions

`KPMultisegmentClassificationStatement` formalizes the classification of Kaplan, Lapid and Zou, Theorem 7.5 (printed p. 1084), for the Kazhdan–Patterson covers of the Hilbert-pairing family. In each rank \(r\) it asserts the clauses of `KPMultisegmentClassificationAtRank`:

1. compatible central characters exist;
2. compatibility depends only on the weak class of the multisegment;
3. the ordered products exist;
4. the products do not depend on the allowed enumeration;
5. the distinguished constituents exist with multiplicity one;
6. irreducible representations have central characters;
7. the classification `Classifies` holds for the Zelevinsky socles;
8. the same holds for the Langlands heads.

This module proves that the classification statement follows from three kinds of input: five Library statements, the Library results cited below, and one further list of assertions in each positive rank. This file does not prove those assertions. They are packaged in a definition. The rank-zero case is entirely covered by the Library.

## Definitions

- `KPRealizationExhausts R`, for a realization predicate `R d ω X` on orderings \(d\) of rank \(r\), central characters \(\omega\) and genuine representations \(X\), for an arbitrary family of covers: every irreducible genuine representation \(X\) of rank \(r\) with central character \(\omega\) satisfies `R d ω X` for some ordering \(d\) compatible with \(\omega\). For `IsZelevinskySocle` and `IsLanglandsHead` this is the exhaustion assertion of Theorem 7.5. It is the second half of the predicate `Classifies` in `KPMultisegmentClassificationAtRank`.
- `KPMultisegmentClassificationRemainderAtRank hn hA K H c D ε r`: the conjunction of the following assertions in rank \(r\).
  - Clause 5 of `KPMultisegmentClassificationAtRank`, word for word: for every allowed ordering \(d\) and every central character \(\omega\), each realization of the socle product has an irreducible socle of Jordan–Hölder multiplicity one with central character \(\omega\). Likewise, each realization of the cosocle product has an irreducible cosocle of multiplicity one with central character \(\omega\).
  - `KPRealizationDeterminesWeakClass` for `IsZelevinskySocle` and for `IsLanglandsHead`: isomorphic realizations have weakly equivalent multisegments.
  - `KPRealizationExhausts` for `IsZelevinskySocle` and for `IsLanglandsHead`.

  Both definitions are internal to the Library. Together they isolate the assertions of Theorem 7.5 that the reduction below takes as hypotheses.

## Statements

The setting is that of `KPMultisegmentEnumerationClause`. Let \(\zeta\) be a primitive \(n\)-th root of unity in \(F\), and let \(H\) be the Hilbert norm residue pairing or its inverse. For each rank \(s\), the cover is given by the cocycle `(steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c)`, with local splitting `D s` and faithful coefficient character `ε`. Both theorems assume the following Library statements:

- `KPSegmentSocleHeadStatement`;
- `KPProductAssociativityStatement`, `KPOneBlockProductStatement`, `KPIrreducibleProductCommutationStatement` and `KPTwoSegmentProductStatement`.

The theorems:

- `kpMultisegmentClassificationAtRank_hilbertFamily_of_remainder`: let \(r\) be a rank, and suppose `KPMultisegmentClassificationRemainderAtRank` holds in rank \(r\) whenever \(r > 0\). Then `KPMultisegmentClassificationAtRank` holds in rank \(r\).
- `kpMultisegmentClassificationStatement_of_remainder`: suppose that `KPMultisegmentClassificationRemainderAtRank` holds for every member of the Hilbert-pairing family, with the same binders as in `KPMultisegmentClassificationStatement`, in every positive rank. Then `KPMultisegmentClassificationStatement` holds.

## Proofs

**Rank `r`.** In rank zero the conclusion is `kpMultisegmentClassificationAtRank_zero`. In positive rank, unfold `KPMultisegmentClassificationAtRank` and supply its eight clauses.

1. Compatible characters exist: `KPMultisegmentOrdering.exists_isCompatible_hilbertFamily`.
2. Compatibility depends only on the weak class: `KPMultisegmentOrdering.isCompatible_iff_of_weakEquivalence_hilbertFamily`.
3. The products exist: `KPMultisegmentOrdering.exists_socleProduct_hilbertFamily` and `KPMultisegmentOrdering.exists_cosocleProduct_hilbertFamily`, from `KPSegmentSocleHeadStatement`.
4. Enumeration independence: `KPMultisegmentOrdering.products_iso_of_sameSegments_hilbertFamily_of_statements`, from the four statements.
5. Distinguished constituents: the first component of the remainder.
6. Central characters of irreducibles: `exists_centralCharacter_of_irreducible_genuine`.
7. and 8. For the first half of each `Classifies` clause, `KPMultisegmentOrdering.isZelevinskySocle_criteria_hilbertFamily` and `KPMultisegmentOrdering.isLanglandsHead_criteria_hilbertFamily` apply to the two `KPRealizationDeterminesWeakClass` components of the remainder. The second halves are the two `KPRealizationExhausts` components.

**The classification statement.** Introduce the binders of `KPMultisegmentClassificationStatement`. The existence of an allowed enumeration of every multisegment is `KPMultisegment.exists_precedenceOrdered_hilbertFamily`. Each rank is the previous theorem, applied to the hypothesis at that family member.
