# Irreducibility and supercuspidality of contragredients

Module
`Langlands.Representation.CuspidalSupport.ContragredientIrreducibilityFromInputsStatement`,
namespace `Langlands.CuspidalSupport`, universe parameters `u, v`.

The module contains one `Prop`-valued definition,
`ContragredientIrreducibilityFromInputsStatement.{u, v}`. It is neither assumed nor proved
here.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French edition dated
9 July 2026, registered as `renard-2026-representations-groupes-reductifs-padiques`,
SHA256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`. VI.2.2,
Corollary (printed p.140 / PDF p.146), whose proof reads: "Ceci découle du théorème et du
corollaire III.1.7." The conclusion is the published
`ContragredientIrreducibilityStatement`; see
[`ContragredientIrreducibilityStatement`](ContragredientIrreducibilityStatement.md).

## The statement

`ContragredientIrreducibilityFromInputsStatement.{u, v}` is the implication

```text
Aubert.General.RationalPointsIrreducibleAdmissibleStatement.{u, v} →
Aubert.General.RepresentedParabolic.LeviJacquetContragredientStatement.{u, v} →
ContragredientIrreducibilityStatement.{u, v}
```

**Conclusion.** `ContragredientIrreducibilityStatement.{u, v}` covers every nonarchimedean
local field `k : Type u` with `T2Space k` and every connected reductive `G` over `k`, with
`G(F)` carrying `RationalPointFamily.pointTopology` and assumed locally compact and
nonarchimedean. For every smooth complex representation `A` of `G(F)` with carrier in
`Type v`, `A` is irreducible if and only if its smooth contragredient `A.contragredient`
is, and `A` is irreducible and supercuspidal (the represented predicate
`Aubert.General.RepresentedParabolic.IsSupercuspidal`: every normalized Jacquet module
along a proper actual rational parabolic vanishes) if and only if `A.contragredient` is.

The implication takes two premises.

1. Jacquet's theorem (Renard VI.2.2, Theorem, printed p.140 / PDF p.146) is
   `Aubert.General.RationalPointsIrreducibleAdmissibleStatement.{u, v}`. For every
   nonarchimedean local field `F : Type u` and every connected reductive `G` over `F`,
   every irreducible smooth complex representation of `RationalPoint F G.X` (with the
   pinned topology `rationalPointTopology F G.X`) with carrier in `Type v` is admissible,
   with finite-dimensional fixed vectors under every open subgroup.
   `Langlands.CuspidalSupport.rationalPointsIrreducibleAdmissible` proves this premise
   at `u, v`. [Statement](../Aubert/General/IrreducibleAdmissibleStatement.md) ·
   [Proof](UniformAdmissibilityProof.md)
2. The statement of the opposite-parabolic Jacquet isomorphism of Renard VI.9.6.2
   (printed p.201 / PDF p.207) is
   `Aubert.General.RepresentedParabolic.LeviJacquetContragredientStatement.{u, v}`.
   It applies over nonarchimedean local fields `k : Type u` with `T2Space k` to connected
   reductive groups `G` with `G(F)` locally compact and nonarchimedean. For every actual
   rational parabolic `P = MN` and every actual rational parabolic `P̄ = M N̄` with the
   same Levi (`mbar ≫ pbar = m ≫ p`) and
   `pointImage p ⊓ pointImage pbar = pointImage (m ≫ p)`, the functors
   `π ↦ r_{P̄}^G(π̃)` and `π ↦ (r_P^G π)~` on smooth representations of `G(F)` with
   carriers in `Type v` are naturally isomorphic (`leviJacquetFunctor` and
   `SmoothRep.contragredientFunctor`).
   `Langlands.Aubert.General.RepresentedParabolic.leviJacquetContragredient` proves
   this premise at `u, v`. [Statement](../Exponents/LeviJacquetContragredientStatement.md) ·
   [Proof](../Exponents/LeviJacquetContragredientProof.md)

## Why these premises

- **Irreducibility.** Renard derives it from the Theorem (irreducible implies admissible)
  and Corollary III.1.7 (for admissible representations, irreducibility passes to and
  from the contragredient). The Lean proof uses premise 1 for the forward direction
  via `SmoothRep.isIrreducible_contragredient_iff` and uses separation by smooth linear
  forms for the reverse direction. For the topology, `rationalPoints G` and
  `RationalPoint k G.X` are definitionally the same type (the sections of `G` over
  `Spec k`), and `RationalPointFamily.pointTopology` is defined as
  `rationalPointTopology k G.X`, so premise 1 applies to the representations of the
  conclusion as they stand.
- **Supercuspidality.** The Library formalizes Renard's VI.2.1 Theorem (a)–(b)
  (printed pp.137–138 / PDF pp.143–144) as `SupercuspidalCoefficientCriterionStatement`,
  proved by `Langlands.Aubert.General.RepresentedParabolic.supercuspidalCoefficientCriterion`.
  It uses the same represented `IsSupercuspidal` predicate and the same field, group,
  topology and representation binders as the corollary. For every smooth complex
  representation in that setting, it characterizes supercuspidality by requiring that
  each matrix coefficient against a smooth dual vector have support contained in
  `C · Z` for some compact `C`, where `Z` is the centre of `G(F)`.
  [Criterion statement](SupercuspidalCoefficientCriterionStatement.md) ·
  [Proof](SupercuspidalCoefficientCriterionProof.md)

  The Lean reduction uses the opposite-parabolic Jacquet isomorphism of VI.9.6.2
  (premise 2). For each proper parabolic `P`, the proof forms the opposite `P̄` with
  `oppositeLeviParabolic` and shows that `P̄` is proper. Applying the isomorphism with
  the parabolics interchanged gives `r_P^G(π̃) ≅ (r_{P̄}^G π)~`, so `r_P^G(π̃)` vanishes
  when `r_{P̄}^G π` does. For the converse, the proof applies the same argument to `π̃`
  and transfers supercuspidality along the admissible bidual isomorphism.

## Faithfulness notes

- **No change to the target.** The conclusion is the published target at the same
  universes `u, v`. Both premises are published closed propositions used at their own
  binders; neither mentions a particular field, group, parabolic or representation, so
  this is a plain implication between closed statements.
- **Strength.** Neither premise is the target or contains it. Premise 1 is Renard's
  Theorem of VI.2.2, which the Corollary's proof cites. Premise 2 is Renard's VI.9.6,
  second Theorem, proved there independently of the VI.2.2 Corollary.
- **Universes.** The field universe `u` and the carrier universe `v` are shared by all
  three statements. Premise 1's own universe parameters are named `u, uV`; here `uV := v`.

## Provenance

Derived. This intermediate implication records the premises of the Lean proof of
Renard VI.2.2, Corollary, in the represented-parabolic interface. Applying the
implication to the two published proofs gives `ContragredientIrreducibilityStatement`.
[Proof of the implication](ContragredientIrreducibilityFromInputsProof.md)

## Imports

| Module | Used for |
| --- | --- |
| `Langlands.Representation.CuspidalSupport.ContragredientIrreducibilityStatement` | the conclusion |
| `Langlands.Representation.Aubert.General.IrreducibleAdmissibleStatement` | premise 1 |
| `Langlands.Representation.Exponents.LeviJacquetContragredientStatement` | premise 2 |
