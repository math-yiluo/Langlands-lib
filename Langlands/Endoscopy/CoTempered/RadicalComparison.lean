import Langlands.Endoscopy.GenericIntertwining.WeylStepIntegral

/-! # The two radical quotients for a maximal reflection -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining MeasureTheory

universe g x

/-- A refinement of the maximal parabolic. The inner radical stays on the
positive side, while the entire maximal radical moves to the opposite side. -/
structure Reflection {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {P M N : Subgroup G} (D : OuterParabolic P M N) where
  fine : Refinement D
  w : G
  maximal : ∀ m : G, m ∈ M ↔ w * m * w⁻¹ ∈ M
  refined : ∀ m : G, m ∈ fine.M ↔ w * m * w⁻¹ ∈ fine.M
  positive : M ⊓ fine.N ≤ movedRadical fine.N w
  opposite : Disjoint N (movedRadical fine.N w)

namespace Reflection
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P M N : Subgroup G} {D : OuterParabolic P M N} (R : Reflection D)

abbrev maximalDomain := WeylQuotient N N R.w
abbrev refinedDomain := WeylQuotient R.fine.N R.fine.N R.w

/-- Agreement of representatives up to the inner radical on the left. -/
def Same (n : N) (n₀ : R.fine.N) : Prop :=
  (n₀ : G) * (n : G)⁻¹ ∈ M ⊓ R.fine.N

end Reflection

/-- Identity on representatives from the maximal radical gives a homeomorphism.
The common coordinates may use different sections of the two quotient maps. -/
def RadicalComparisonStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {P M N : Subgroup G} {D : OuterParabolic P M N}
    (R : Reflection D),
    ∃ e : R.maximalDomain ≃ₜ R.refinedDomain,
      (∀ (n : N) (n₀ : R.fine.N), R.Same n n₀ → e (Quotient.mk _ n) = Quotient.mk _ n₀) ∧
      ∀ [MeasurableSpace R.maximalDomain] [BorelSpace R.maximalDomain]
        [MeasurableSpace R.refinedDomain] [BorelSpace R.refinedDomain]
        {X : Type x} [MeasurableSpace X] (μ : Measure X) (ν : Measure R.maximalDomain)
        (ν₀ : Measure R.refinedDomain) (u : X → N) (u₀ : X → R.fine.N),
        (∀ t, R.Same (u t) (u₀ t)) →
        MeasurePreserving (fun t => Quotient.mk _ (u t)) μ ν →
        MeasurePreserving (fun t => Quotient.mk _ (u₀ t)) μ ν₀ →
        MeasurePreserving e ν ν₀

end Langlands.Endoscopy.CoTempered.MainDiagram
