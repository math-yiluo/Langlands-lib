# Irreducible tempered representations as subrepresentations of induced discrete series: proof

Module `Langlands.Representation.Exponents.TemperedIrreducibleDiscreteSeriesProof`,
namespace `Langlands.Aubert.General.RepresentedParabolic`.

`temperedIrreducibleDiscreteSeries` proves exactly the published proposition
`TemperedIrreducibleDiscreteSeriesStatement.{u, v}` (module
`Langlands.Representation.Exponents.TemperedIrreducibleDiscreteSeriesStatement`)
at arbitrary field universe `u` and representation-carrier universe `v`.
[Statement](TemperedIrreducibleDiscreteSeriesStatement.md)

The proposition is the first assertion of the Theorem of VII.2.6 of David Renard,
*Représentations des groupes réductifs p-adiques*, French edition dated 9 July 2026,
printed p.231 / PDF p.237, with its proof on printed pp.231–232 / PDF pp.237–238
(registered source `renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`). It says that an
irreducible smooth representation `π` of `G(F)` is tempered if and only if `π` is a
subrepresentation of the normalized induction `i_P^G σ` of an irreducible
representation `σ` of a Levi subgroup `M` that is square-integrable modulo the center.
In the Lean proposition temperedness is `IsNormalizedExponentTempered hG π`, `P` ranges
over every actual rational parabolic `p : P ⟶ G` with rational Levi `l : M ⟶ P` and
matching geometric unipotent radical `r`, square-integrability of `σ` is
`IsSquareIntegrableModCenter σ.representation haar` for every Borel measurable
structure and Haar measure on `M(F) ⧸ Z(M(F))`, and "subrepresentation" is an
injective intertwiner from `π` into `(leviInductionFunctor p l r hp hr hl hmul).obj σ`.

The theorem has no hypotheses. It keeps every quantifier of the proposition: every
nonarchimedean local field `k : Type u` with its valuation, topology and Hausdorff
instances, every connected reductive `G`, the canonical point topology on `G(k)` with
the local-compactness and nonarchimedean-group instances, and every irreducible smooth
complex representation `π` with carrier in universe `v`. It adds no standardness of the
parabolics and no admissibility, finite-length, central-character,
presentation-existence, Jacquet-admissibility, quotient-compactness or
Iwahori-contraction premise. The Lean check reports the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## The implemented proof

The proof is one application of the published implication
`temperedIrreducibleDiscreteSeries_of_inputs` (module
`TemperedIrreducibleDiscreteSeriesReduction`), which derives the proposition from four
published propositions, to the published proofs of these four propositions:

| Input of the implication | Published proof | Source |
| --- | --- | --- |
| `SquareIntegrableNormalizedTemperedStatement.{u, v}` | `squareIntegrableNormalizedTempered` (module `SquareIntegrableNormalizedTemperedProof`) | VII.2.1, Remark 2 |
| `LeviInductionNormalizedTemperedStatement.{u, v}` | `leviInductionNormalizedTempered` (module `LeviInductionNormalizedTemperedProof`) | VII.2.2, Lemma |
| `ArbitraryParabolicQuotientCompactStatement.{u}` | `arbitraryParabolicQuotientCompact` (module `ArbitraryParabolicQuotientCompactProof`) | compactness of `P(F)\G(F)` |
| `TemperedSquareIntegrableUnitaryPartStatement.{u, v}` | `temperedSquareIntegrableUnitaryPart` (module `TemperedSquareIntegrableUnitaryPartProof`) | VII.2.4, Lemma |

The Lean term is

```
temperedIrreducibleDiscreteSeries_of_inputs squareIntegrableNormalizedTempered
  leviInductionNormalizedTempered arbitraryParabolicQuotientCompact
  temperedSquareIntegrableUnitaryPart
```

All four proofs are used at the universes of the target, `u` for the field and `v`
for the carrier, so no universe is specialized.

The implication proves the two directions as follows.

1. **Sufficiency.** Let `σ` be square-integrable modulo the center of `M(F)` for every
   Haar measure, and let `f` be an injective intertwiner from `π` into the normalized
   induction of `σ`. With the Borel structure and Mathlib's Haar measure on
   `M(F) ⧸ Z(M(F))`, VII.2.1 Remark 2 for the connected reductive group `M` makes `σ`
   normalized-exponent tempered; the VII.2.2 Lemma makes its normalized induction
   tempered; and the published
   `IsNormalizedExponentTempered.of_injective_intertwining` passes temperedness back to
   `π` along `f`. This is
   `isNormalizedExponentTempered_of_squareIntegrable_induction_embedding`; it does not
   use the irreducibility of `σ` or of `π`.
2. **Necessity.** This is the published
   `IsNormalizedExponentTempered.exists_squareIntegrable_induction_embedding` (module
   `TemperedMinimalSquareIntegrable`), which follows the source proof with arbitrary
   actual parabolics in place of standard ones. It chooses an actual parabolic
   minimal, for inclusion of ranges, among those at which the unitary Jacquet part of
   `π` is nonzero (`minimalUnitaryJacquetSupport`). There the unitary Jacquet part is
   a finitely generated module, and `unitaryJacquetIrreducibleQuotient` chooses an
   irreducible quotient `σ` of it. The VII.2.3 Lemma (`unitaryJacquetPartTempered`)
   makes `σ` tempered, minimality makes every proper unitary Jacquet part of `σ`
   vanish, and the VII.2.4 Lemma then makes `σ` square-integrable modulo the center
   for every Haar measure (`IsMinimal.isSquareIntegrableModCenter_quotient`).
   Frobenius reciprocity gives the intertwiner
   `temperedUnitaryJacquetQuotientInductionMap` from `π` into the normalized induction
   of `σ`, which is injective because `π` is irreducible
   (`temperedUnitaryJacquetQuotientInductionMap_injective`). The quotient selection
   takes the compactness of `P(F)\G(F)`, from
   `ArbitraryParabolicQuotientCompactStatement`, as an instance argument.

## Relation to the source proof

Renard proves necessity with a standard parabolic `P` minimal among those with
`(r_P^G π)_0 ≠ 0`. The Lean proof chooses an inclusion-minimal actual rational
parabolic with nonzero unitary Jacquet part. The order is inclusion of the ranges as
subgroup functors of `G` (`UnitaryJacquetSupportData.IsMinimal`): every supporting
range contained in the chosen one equals it. Such a parabolic need not be contained
in every other supporting parabolic. No reduction to standard parabolics is needed.
The remaining steps are those of the source: finite generation and an irreducible
quotient of the unitary Jacquet module, the Lemmas of VII.2.3 and VII.2.4, and
Frobenius reciprocity. Sufficiency follows the source argument through
VII.2.1 Remark 2 and VII.2.2.

The uniqueness assertion of the same Theorem is the separate proposition
`TemperedIrreducibleDiscreteSeriesUniquenessStatement`, proved by
`temperedIrreducibleDiscreteSeriesUniqueness` (module
`TemperedIrreducibleDiscreteSeriesUniquenessProof`); this module does not use it.
