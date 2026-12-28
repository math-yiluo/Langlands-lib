import Langlands.Stabilization.Ordinary.Spectral.FiniteExpansion
import Langlands.Stabilization.Ordinary.Spectral.FiniteSlices

/-! # Discrete comparisons with finite residual support at each radius -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000

open scoped Classical NNReal
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters

open AdelicDiscrete DiscretePowers Multiplier

universe w u v
variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
  (P : Parameters.{w,u,v} A)

/-- Only support on the original test is needed, separately at each radius. -/
def FiniteResidual (i : ι) (x : (A.site i).Test) : Prop :=
  ∀ t, 0 ≤ t → (Function.support fun ω => P.residualSlice i id ω t x).Finite

section Profiles

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom DiscreteComponent.haar
  Langlands.TraceFormula.Ordinary.componentFintype

theorem finiteResidual_of_profiles
    (hf : ∀ i s, 0 ≤ s → ∀ j, ((A.site i).data.component j).FiniteProfiles s)
    (i : ι) (x : (A.site i).Test) : P.FiniteResidual i x := by
  intro t ht
  exact ((P.finite_visibleLabels hf i t ht x).image id).subset (P.residualSlice_support i id t x)

end Profiles

variable {P} {i : ι} {M : (A.site i).data.Level} {f : M.Tests}
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]
  {ρ : W →* V ≃ₗᵢ[ℝ] V} [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Z : Representatives ρ (P.Ω i)} {u : (V → ℂ) → M.Tests}

theorem differenceSliceAt_of_not_quasi (hq : ¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (t : ℝ) (ω : P.Ω i) :
    P.differenceSliceAt i t M f ω = -P.residualSlice i id ω t (extend M f) := by
  rw [differenceSliceAt, endoscopicSlice, ite_eq_right hq, add_zero, P.residualSlice_eq,
    LinearMap.sub_apply, neg_sub]

theorem FiniteResidual.differenceExpansion (hf : P.FiniteResidual i (extend M f))
    (hu : ActsOn Z M f u) :
    FiniteExpansion Z (fun t g => A.differenceAt i t M (u g))
      (fun t => P.differenceSliceAt i t M f) := by
  intro t ht
  constructor
  · refine (hf t ht).subset ?_
    intro ω hω
    change P.differenceSliceAt i t M f ω ≠ 0 at hω
    by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
    · exact False.elim (hω (by rw [differenceSliceAt, P.endoscopicSlice_quasi i hq, sub_self]))
    · rw [differenceSliceAt_of_not_quasi hq, neg_ne_zero] at hω
      exact hω
  · intro N hN g hg
    have h := hu t ht N hN g hg
    refine ((P.hasSum_endoscopicSlice i id t (extend M (u g))).sub
      (P.hasSum_traceSlice i id t (extend M (u g)))).congr_fun ?_
    intro ω
    simp only [differenceSliceAt, h.endoscopic_eq, h.trace_eq, mul_sub]

theorem FiniteResidual.stableExpansion (hf : P.FiniteResidual i (extend M f))
    (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) (hu : ActsOn Z M f u) :
    FiniteExpansion Z (fun t g => A.stableAt i hq t M (u g))
      (fun t => P.stableSliceAt i hq t M f) := by
  intro t ht
  refine ⟨hf t ht, ?_⟩
  intro N hN g hg
  exact (P.hasSum_residualSlice i id t (extend M (u g))).congr_fun fun ω =>
    ((hu t ht N hN g hg).residual_eq ω).symm

variable [Fintype W] {r k τ : ℝ} (R : P.Radii)

/-- Separate the endoscopic minus ordinary comparison on one test. -/
theorem differenceSliceAt_zero_of_finite (hk : 0 < k)
    (hf : P.FiniteResidual i (extend M f)) (hu : ActsOn Z M f u)
    (he : LeviEstimate ρ r k τ fun t g => A.differenceAt i t M (u g))
    (ω : P.Ω i) (hω : R.height i ω = τ) : P.differenceSliceAt i τ M f ω = 0 := by
  refine he.zero_of_finite hk (hf.differenceExpansion hu) ω ?_
  intro t ht hne
  by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
  · rw [differenceSliceAt, P.endoscopicSlice_quasi i hq, sub_self]
  · rw [differenceSliceAt_of_not_quasi hq, R.residual_zero i t ht ω (hω ▸ hne.symm),
      LinearMap.zero_apply, neg_zero]

/-- Separate the quasisplit stable comparison on one test. -/
theorem stableSliceAt_zero_of_finite (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (hk : 0 < k) (hf : P.FiniteResidual i (extend M f)) (hu : ActsOn Z M f u)
    (he : LeviEstimate ρ r k τ fun t g => A.stableAt i hq t M (u g))
    (ω : P.Ω i) (hω : R.height i ω = τ) : P.stableSliceAt i hq τ M f ω = 0 := by
  refine he.zero_of_finite hk (hf.stableExpansion hq hu) ω ?_
  intro t ht hne
  rw [stableSliceAt, R.residual_zero i t ht ω (hω ▸ hne.symm), LinearMap.zero_apply]

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters
