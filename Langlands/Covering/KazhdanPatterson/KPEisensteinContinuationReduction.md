# Reduction of the continuation of the Kazhdan–Patterson Eisenstein series

Kazhdan and Patterson state Theorem II.1.3 of *Metaplectic forms* for the adelic
Kazhdan–Patterson cover \(E\) of \(\mathrm{GL}_r(\mathbb A_K)\) and the sections
\(\mathcal F_0(\omega)\). Its first part is the Library statement
[`KPEisensteinContinuationStatement`](KPEisensteinContinuationStatement.md): the Eisenstein
series \(E(f,\nu)\) and the normalized intertwining operators \(\mathrm M(w,\nu)\) continue
meromorphically, with one open dense domain for each character, the continued operators preserve
the sections, and the functional equation and the cocycle relation hold. This module derives
that statement from statements about all smooth sections in the form of Bernstein–Lapid,
Theorem 2.3. These are stated in
[`KPCoverEisensteinInstance`](KPCoverEisensteinInstance.md),
[`KPCoverSmoothCocycleStatement`](KPCoverSmoothCocycleStatement.md) and
[`KPCoverSmoothCocycleReduction`](KPCoverSmoothCocycleReduction.md).

The module proves implications only. It does not prove `KPCoverSmoothSectionsStatement`,
`KPCoverSmoothIntertwiningCocycleStatement` or `KPCoverSmoothCompositionContinuityStatement`.

## Statements

- `Langlands.KazhdanPatterson.kpEisensteinContinuation_of_smoothSections_cocycle` proves

  `KPCoverSmoothSectionsStatement → KPCoverSmoothIntertwiningCocycleStatement →
  KPEisensteinContinuationStatement`.

  `KPCoverSmoothSectionsStatement` is Bernstein–Lapid, Theorem 2.3 (1), (3), (4), (6), for all
  smooth sections of the cover. It has four clauses: continuations of the Eisenstein series
  (with one domain for each character, and also in Fréchet form); continuations of the
  intertwining integrals, with the continued operators valued in the sections; the functional
  equation; and singularities along root hyperplanes. The continuations agree with the series
  and the integrals for sufficiently regular real part.
  `KPCoverSmoothIntertwiningCocycleStatement` is Theorem 2.3 (5), the cocycle relation, for
  any such continuations at parameters where they are all regular.
- `Langlands.KazhdanPatterson.KPEisensteinContinuationReductionStatement` is the implication

  `KPCoverSmoothSectionsStatement → KPCoverSmoothCompositionContinuityStatement →
  KPEisensteinContinuationStatement`,

  and `kpEisensteinContinuation_of_smoothSections_compositionContinuity` proves it.
  `KPCoverSmoothCompositionContinuityStatement` (stated in `KPCoverSmoothCocycleReduction`) is
  the continuity of the composite \(\nu\mapsto \mathrm M(w',w\nu)\,\mathrm M(w,\nu)f\) at the
  points where both continued operators are holomorphic.

All three statements are universe polymorphic, and both theorems hold at every universe `u`.

## Proof

1. *From the smooth sections and the cocycle relation.* Fix the cover data, an injective
   character `ε` of the roots of unity and a Haar measure `μ` on the adeles with
   `IsCovolumeOneAdeleHaar μ`, as in `KPEisensteinContinuationStatement`. Instantiating
   `KPCoverSmoothSectionsStatement` at these data gives its four clauses. The first three are
   used: the continuations of the Eisenstein series, the continuations of the intertwining
   integrals and the functional equation. The fourth, about singularities along root
   hyperplanes, is not used. Instantiating
   `KPCoverSmoothIntertwiningCocycleStatement` at the same data gives the cocycle relation.
   These are the hypotheses of `kpEisensteinContinuationProperties_of_smoothSections` in
   [`KPEisensteinContinuationAssembly`](KPEisensteinContinuationAssembly.md). For the
   Eisenstein clause, the assembly asks for only two of its three properties: agreement with the
   series for sufficiently regular real part and meromorphy on the domain. The proof keeps
   those two and drops the third, the Fréchet form. The assembly then returns
   `KPEisensteinContinuationProperties` for these data, which is the conclusion of
   `KPEisensteinContinuationStatement`.
2. *From the smooth sections and composition continuity.* The Library proves
   `kpCoverSmoothConstantTermStatement_of_smoothSections : KPCoverSmoothSectionsStatement →
   KPCoverSmoothConstantTermStatement` and `kpCoverSmoothIntertwiningCocycleStatement_of_inputs`,
   which derives `KPCoverSmoothIntertwiningCocycleStatement` from
   `KPCoverSmoothSectionsStatement`, `KPCoverSmoothConstantTermStatement` and
   `KPCoverSmoothCompositionContinuityStatement`. Composing these with step 1 proves
   `KPEisensteinContinuationReductionStatement`.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
  35–142. Literature ID `kazhdan-patterson-1984-metaplectic-forms`,
  SHA-256 `0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
  §II.1: the space \(\mathcal F_0(\omega)\), printed p. 108; Theorem II.1.3, printed p. 111.
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
  J. Amer. Math. Soc. 37 (2024), 187–234. Literature ID
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein`,
  SHA-256 `58ab0c92242c29f17cc38fcfde3d73082e15f023a033c1c808282eb783f293b1`.
  §2.2, Theorem 2.3 (1), (3), (4), (5), (6), p. 191.
