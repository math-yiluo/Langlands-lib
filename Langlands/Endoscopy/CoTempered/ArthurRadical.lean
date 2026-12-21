import Langlands.Endoscopy.CoTempered.RadicalMeasure
import Langlands.Group.LeftQuotient

/-! # The two measures for a maximal reflection from one opposite quotient -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ReflectionAdjoint
open Aubert.General GenericIntertwining MainDiagram MeasureTheory HarmonicAnalysis
open scoped ENNReal

universe u g

/-- Calibration of the absolute value of the invariant top form in a fixed
additive chart. The field measure in the application is self-dual. -/
def ArthurBox {F : Type u} [AddCommGroup F] [TopologicalSpace F] [MeasurableSpace F]
    (dx : AdditiveHaarMeasure F) {G : Type g} [Group G] [TopologicalSpace G]
    {U N : Subgroup G} [MeasurableSpace (WeylQuotient U N 1)]
    {d e : ℕ} (C : RadicalChart F N d e) (ξ : Measure (WeylQuotient U N 1))
    (s : Set F) : Prop :=
  ξ ((fun n : N => (Quotient.mk _ n : WeylQuotient U N 1)) '' C.box s) =
    dx.measure s ^ (d + e)

/-- A common opposite quotient with right-invariant measure supplies both
Weyl measures by the identity on radical representatives. Calibration on one
box is equivalent to agreement with the self-dual additive chart. -/
def ArthurRadicalStatement : Prop :=
  ∀ {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [LocallyCompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    (ψ : UnitaryAdditiveCharacter F) (dx : {δ : AdditiveHaarMeasure F // IsSelfDual ψ δ})
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {P L N : Subgroup G} {O : OuterParabolic P L N}
    (R : Reflection O) [MeasurableSpace N] [BorelSpace N]
    [MeasurableSpace R.maximalDomain] [BorelSpace R.maximalDomain]
    [MeasurableSpace R.refinedDomain] [BorelSpace R.refinedDomain]
    [MeasurableSpace (WeylQuotient N N R.w⁻¹)] [BorelSpace (WeylQuotient N N R.w⁻¹)]
    {d e : ℕ} (C : RadicalChart F N d e)
    (U : Subgroup G) [MeasurableSpace (WeylQuotient U N 1)] [BorelSpace (WeylQuotient U N 1)]
    (ξ : Measure (WeylQuotient U N 1)) [IsFiniteMeasureOnCompacts ξ]
    (μ : Measure R.maximalDomain) (μ' : Measure (WeylQuotient N N R.w⁻¹))
    (i : WeylQuotient U N 1 → R.maximalDomain)
    (j : WeylQuotient U N 1 → WeylQuotient N N R.w⁻¹),
    Disjoint N U → ξ ≠ 0 →
    (∀ n : N, MeasurePreserving (QuotientIntegration.rightTranslate
      ((movedRadical U 1).subgroupOf N) n) ξ ξ) →
    (∀ n : N, i (Quotient.mk _ n) = Quotient.mk _ n) →
    (∀ n : N, j (Quotient.mk _ n) = Quotient.mk _ n) →
    MeasurePreserving i ξ μ → MeasurePreserving j ξ μ' →
    ∃ dn : Measure N, dn.IsHaarMeasure ∧ dn.IsMulRightInvariant ∧
      MeasurePreserving (fun n : N => (Quotient.mk _ n : R.maximalDomain)) dn μ ∧
      MeasurePreserving (fun n : N => (Quotient.mk _ n : WeylQuotient N N R.w⁻¹)) dn μ' ∧
      ∀ s : Set F, dx.val.measure s ≠ 0 → dx.val.measure s ≠ ⊤ →
        (dn = C.volume dx.val ↔ ArthurBox dx.val C ξ s)

end Langlands.Endoscopy.CoTempered.ReflectionAdjoint
