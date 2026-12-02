# Proof of `ContragredientIrreducibilityStatement` (Renard VI.2.2, Corollary)

Lean module `Langlands.Representation.CuspidalSupport.ContragredientIrreducibilityProof`,
namespace `Langlands.CuspidalSupport`, universe parameters `u, v`.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French edition dated
9 July 2026, registered as `renard-2026-representations-groupes-reductifs-padiques`,
SHA256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`: VI.2.2,
Corollary (printed p.140 / PDF p.146). A smooth representation `π` of `G` is irreducible
(resp. irreducible supercuspidal) if and only if `π̃` is; the source proves it by "Ceci
découle du théorème et du corollaire III.1.7".

## Main declaration

### `contragredientIrreducibility`

```text
theorem contragredientIrreducibility : ContragredientIrreducibilityStatement.{u, v}
```

Its type is exactly the published statement
[`ContragredientIrreducibilityStatement`](ContragredientIrreducibilityStatement.md), at
the same universe parameters `u` (the field `k`) and `v` (the carrier of the
representation), with no added hypothesis. For every nonarchimedean local field `k`,
connected reductive `G` over `k` with the point topology
`Aubert.General.RationalPointFamily.pointTopology` on `G(F)` (locally compact and
nonarchimedean) and every `A : SmoothRep.{0, u, v} ℂ G(F)`:

- `A` is irreducible if and only if `A.contragredient` is, and
- `A` is irreducible and `Aubert.General.RepresentedParabolic.IsSupercuspidal` if and only
  if `A.contragredient` is.

The inspection of the theorem reports only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Proof

The proof is one application of three published theorems:

```text
contragredientIrreducibilityFromInputs.{u, v}
  rationalPointsIrreducibleAdmissible.{u, v}
  Aubert.General.RepresentedParabolic.leviJacquetContragredient.{u, v}
```

1. `contragredientIrreducibilityFromInputs`
   ([proof](ContragredientIrreducibilityFromInputsProof.md)) proves
   `ContragredientIrreducibilityFromInputsStatement.{u, v}`: the implication
   `RationalPointsIrreducibleAdmissibleStatement.{u, v} →
   LeviJacquetContragredientStatement.{u, v} → ContragredientIrreducibilityStatement.{u, v}`.
2. `rationalPointsIrreducibleAdmissible` ([proof](UniformAdmissibilityProof.md)) proves
   `Aubert.General.RationalPointsIrreducibleAdmissibleStatement.{u, v}`, Jacquet's theorem
   (Renard VI.2.2, Theorem): every irreducible smooth complex representation of `G(F)`
   with carrier in `Type v` is admissible.
3. `Aubert.General.RepresentedParabolic.leviJacquetContragredient`
   ([proof](../Exponents/LeviJacquetContragredientProof.md)) proves
   `Aubert.General.RepresentedParabolic.LeviJacquetContragredientStatement.{u, v}`, the
   second Theorem of Renard VI.9.6: for an actual rational parabolic `P = MN` and an
   actual rational parabolic `P̄ = MN̄` with the same Levi and `P(F) ∩ P̄(F) = M(F)`,
   `r_{P̄}^G(π̃) ≅ (r_P^G π)~` naturally in `π`.

The three are used at the same universe parameters as the target, so the two premises of
the conditional theorem are supplied exactly.

## Route of the conditional theorem

For the reader's convenience, `contragredientIrreducibilityFromInputs` argues as follows
(its page gives the details).

- **Irreducibility, `π ⇒ π̃`.** Jacquet's theorem makes an irreducible `π` admissible, and
  the published `SmoothRep.isIrreducible_contragredient_iff` (Renard III.1.7) gives `π̃`
  irreducible. Compact open subgroups of `G(F)` are cofinal among open subgroups because
  `G(F)` is locally compact and nonarchimedean.
- **Irreducibility, `π̃ ⇒ π`.** The published `isIrreducible_of_smoothContragredient`,
  with smooth separation `smoothBidual_injective_of_compact_cofinal`; no admissibility is
  needed.
- **Supercuspidality, `π ⇒ π̃`.** For a proper parabolic `P = MU`, the actual opposite
  `oppositeLeviParabolic` is a proper parabolic `P̄ = MŪ` with the same Levi and
  `P(F) ∩ P̄(F) = M(F)`. VI.9.6, applied with the roles of `P` and `P̄` exchanged, gives
  `r_P(π̃) ≅ (r_{P̄} π)~`, which vanishes because `r_{P̄} π` does.
- **Supercuspidality, `π̃ ⇒ π`.** `π` is irreducible by the second step and admissible by
  Jacquet's theorem, so `π ≅ π̃̃` (`SmoothRep.bidualIso`); the previous step applied to
  `π̃` makes `π̃̃` supercuspidal, and supercuspidality passes along the isomorphism.

The supercuspidality argument uses the opposite-parabolic Jacquet-module isomorphism of
VI.9.6. For the same `IsSupercuspidal` predicate,
`Aubert.General.RepresentedParabolic.supercuspidalCoefficientCriterion` proves the
VI.2.1 characterization by matrix coefficients with compact support modulo the centre.
[Coefficient criterion proof](SupercuspidalCoefficientCriterionProof.md)

## Imports

| Module | Used for |
| --- | --- |
| `Langlands.Representation.CuspidalSupport.ContragredientIrreducibilityFromInputsProof` | `contragredientIrreducibilityFromInputs`; transitively the target statement `ContragredientIrreducibilityStatement` |
| `Langlands.Representation.CuspidalSupport.UniformAdmissibilityProof` | `rationalPointsIrreducibleAdmissible` |
| `Langlands.Representation.Exponents.LeviJacquetContragredientProof` | `Aubert.General.RepresentedParabolic.leviJacquetContragredient` |
