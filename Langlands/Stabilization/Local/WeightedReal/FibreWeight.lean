import Langlands.Stabilization.Local.WeightedReal.FiniteLift
import Langlands.Stabilization.Local.WeightedReal.ContinuedWeight

/-! # Transport of the chamber limit to the fibres of induction -/

noncomputable section

open MeasureTheory Langlands.GMFamily Langlands.TraceFormula.Ordinary.WeightedCharacter
open TraceChambers

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z s t b c

/-- If each normalized map agrees in the compact realization after projection
to each Levi type, its continued weight acts fibrewise through the maximal
Levi weight. The exceptional sets may depend on all the data being tested. -/
def FibreWeightStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
  ∀ A : Finset E, A ⊆ R → (∀ α ∈ A, restrictedRoot a α ≠ 0) →
  ∀ r s : E → ℂ → ℂ, (∀ α ∈ A, IsOppositePair (r α) (s α)) →
  ∀ {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {F : Submodule ℂ V} (L : Submodule ℂ F) [FiniteDimensional ℂ L]
    {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
    (N : ∀ S, StrongDual ℝ a → L ≃ₗᵢ[ℂ] K S), RankOneTransitions (H := ↥L) R a N →
    (∀ S ∈ parabolics R a, ∀ v, AnalyticOnNhd ℝ (fun x => N S x v) Set.univ) →
  ∀ {X : Type z} [MeasurableSpace X] (μ : Measure X)
    {Z : Type s} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [TopologicalSpace.SeparableSpace Z]
    (j : V →L[ℂ] Lp Z 2 μ) {I : Type t} {H : I → Type b} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    (ℓ : ∀ i, Z →L[ℂ] H i) {C : I → Finset E → Type c}
    [∀ i S, NormedAddCommGroup (C i S)] [∀ i S, InnerProductSpace ℂ (C i S)]
    (M : ∀ i S, StrongDual ℝ a → H i ≃ₗᵢ[ℂ] C i S),
    (∀ i, RankOneTransitions R a (M i)) →
    (∀ i, ∀ S ∈ parabolics R a, ∀ v, AnalyticOnNhd ℝ (fun x => M i S x v) Set.univ) →
    (∀ i, ∀ S ∈ parabolics R a, ∃ T : K S → X → C i S,
      ∀ y (v : L), ∀ᵐ k ∂μ, T (N S y v) k = M i S y (ℓ i (j v.val.val k))) →
  ∀ x : StrongDual ℝ a,
    let B := continuedWeight (H := ↥L) R a A r s N x
    let D := fun i => continuedWeight R a A r s (M i) x
    (∀ v : L, ∀ᵐ k ∂μ, ∀ i, ℓ i (j (B v).val.val k) = D i (ℓ i (j v.val.val k))) ∧
    ∀ (U : Submodule ℂ Z) (W : U →ₗ[ℂ] Z),
      (∀ y z : Z, (∃ h : y ∈ U, W ⟨y, h⟩ = z) ↔ ∀ i, ℓ i z = D i (ℓ i y)) →
      IsClosedWeight U W ∧ ActsFibrewise L B j U W

end Langlands.Stabilization.Local.WeightedReal
