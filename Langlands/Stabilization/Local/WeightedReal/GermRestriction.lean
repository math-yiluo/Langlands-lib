import Langlands.Stabilization.Local.WeightedReal.GermEvaluation

/-! # Restriction of logarithmic germ lifts from smaller root systems -/

noncomputable section

open Classical Filter Langlands.GMFamily
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

universe u v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R T : Finset E} {a : Submodule ℝ E}

/-- The ambient regular locus maps to the regular locus for a smaller collection of forms. -/
def restrictRegular (h : projectedForms T a ⊆ projectedForms R a) (H : regular R a) : regular T a :=
  ⟨H.val, fun α hα => H.property α (h hα)⟩

/-- Evaluation after pullback through the inclusion of regular loci. -/
def RestrictionLaws {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T R : Finset E} {a : Submodule ℝ E}
    (h : projectedForms T a ⊆ projectedForms R a) : Prop :=
  (∀ c : ℝ, Tendsto (restrictRegular h) (approach R a c) (approach T a c)) ∧
  (∀ u : logFunctions T a, u.val ∘ restrictRegular h ∈ logFunctions R a) ∧
  (∀ u : regular T a → ℂ, WeaklyZero T a u → WeaklyZero R a (u ∘ restrictRegular h)) ∧
  ∀ (D : Type v) [AddCommGroup D] [Module ℂ D] (z z' : logFunctions T a ⊗[ℂ] D),
    toTensorGerm T a D z = toTensorGerm T a D z' →
    ∀ A : regular R a → D →ₗ[ℂ] ℂ,
      (∀ d : D, ∃ v : logFunctions R a, WeaklyEquivalent R a (fun H => A H d) v.val) →
      WeaklyEquivalent R a (fun H => A H (evalLift T a D (restrictRegular h H) z))
        (fun H => A H (evalLift T a D (restrictRegular h H) z'))

/-- Invariance along the split centre, restriction to adequate domains and independence
of the smaller-Levi lift in the scalar expansion of MW V.6.2. -/
def GermRestrictionStatement {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E) : Prop :=
  IsRootSet R → IsLeviSpace R a →
  (∀ (H : regular R a) (Y : a), (Y - H.val).val ∈ centralSpace R →
    ∃ hY : Y ∈ regular R a, ∀ u : logFunctions R a, u.val ⟨Y, hY⟩ = u.val H) ∧
  ∀ T : Finset E, T ⊆ R → IsRootSet T → IsLeviSpace T a →
    projectedForms T a ⊆ projectedForms R a ∧
    ∀ h : projectedForms T a ⊆ projectedForms R a, RestrictionLaws.{u,v} h

#check RestrictionLaws
#check GermRestrictionStatement

end Langlands.Stabilization.Local.WeightedReal.LogGerms
