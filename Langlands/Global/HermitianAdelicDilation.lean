import Langlands.Global.HermitianAdelicFrame

/-! # Uniform bounds on dilated adelic frame tests -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Set
open Langlands.Shimura
open scoped TensorProduct ENNReal ContDiff

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
local notation "A" => ℝ ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Xf" => (Bf × Bf × Bf)

private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : MeasurableSpace Bf := borel _

variable (a : rationalLevels σ)
variable (dx : Measure (ℝ ⊗[ℚ] B)) (dw : Measure σ.realSkew) (dy : Measure (ℝ ⊗[ℚ] B)ˣ)
    (L : Submodule ℤ B)
    (ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B)))
    (m : rationalLevels σ → ℝ)

/-- The normalized dilation acts only at infinity. -/
def adelicFrameDilation (t : ℝ) (Φ : X × Xf → ℂ) (p : X × Xf) : ℂ :=
  t ^ (3 * finrank ℝ σ.realSkew) • Φ (t • p.1, p.2)

variable [IsSimpleRing B] [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]
  [Submodule.IsLattice ℚ L]

/-- Absolute integrals satisfy the same bound as the complex integrals. -/
theorem frameMeasureSum_dilation_norm_bound (hσ : σ.IsSecondKind)
    (hν : ∀ i, ∀ᵐ x ∂ν i, finiteFrameValue σ a x = finiteLevel σ i)
    (hg : (frameMeasureSum σ a dx dw dy L ν m).HasTemperateGrowth)
    (K : Set (SchwartzMap X ℂ)) (hK : IsCompact K) :
    ∃ M : ℝ, ∀ φ ∈ K, ∀ t : ℝ, 1 ≤ t →
      Integrable (fun x => ‖frameDilation σ t φ x‖) (frameMeasureSum σ a dx dw dy L ν m) ∧
      (∫ x, ‖frameDilation σ t φ x‖ ∂frameMeasureSum σ a dx dw dy L ν m) ≤ M := by
  obtain ⟨r, ρ, δ, hδ, hρ, he⟩ := exists_frameMeasureSum_decomposition σ a dx dw dy L ν m hν
  rw [he] at hg ⊢
  obtain ⟨k, hk⟩ := hg.exists_integrable
  rw [integrable_add_measure] at hk
  let μ := r • frameMeasure σ a dx dw dy 0
  let d := 3 * finrank ℝ σ.realSkew
  let : μ.HasTemperateGrowth := ⟨k, hk.1⟩
  let : ρ.HasTemperateGrowth := ⟨k, hk.2⟩
  obtain ⟨M, hM⟩ := integral_dilation_bound μ K hK 0 zero_lt_one (by simp)
  obtain ⟨N, hN⟩ := integral_dilation_bound ρ K hK d (pow_pos hδ d)
    (hρ.mono fun x hx => pow_le_pow_left₀ hδ.le hx d)
  refine ⟨M + N, fun φ hφ t ht => ?_⟩
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have h₁ := (hM φ hφ t ht).1.norm
  have h₂ := (hN φ hφ t ht).1.norm
  simp only [frameDilation, norm_smul, Real.norm_of_nonneg (pow_nonneg ht0 _)]
  refine ⟨(integrable_add_measure.mpr ⟨h₁, h₂⟩).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add_measure h₁ h₂, mul_add]
  refine add_le_add ?_ (hN φ hφ t ht).2
  have hi : Integrable φ μ := by simpa using (hM φ hφ 1 le_rfl).1
  have h := integral_frameMeasure_zero_bound σ a dx dw dy hσ r (fun x => (‖φ x‖ : ℂ)) t ht
    hi.norm.ofReal h₁.ofReal
  simp only [integral_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg
    (fun _ => norm_nonneg _))] at h
  exact h.trans (by simpa only [one_smul, pow_zero, one_mul] using (hM φ hφ 1 le_rfl).2)

variable [∀ i, SFinite (ν i)]

/-- Uniform estimate for every adelic test dominated by a common finite box
and the absolute value of a member of a compact real Schwartz family. -/
theorem adelicFrameDilation_bound (hσ : σ.IsSecondKind)
    (hν : ∀ i, ∀ᵐ x ∂ν i, finiteFrameValue σ a x = finiteLevel σ i)
    (hg : (frameMeasureSum σ a dx dw dy L ν m).HasTemperateGrowth)
    (K : Set (SchwartzMap X ℂ)) (hK : IsCompact K) :
    ∃ M : ℝ, ∀ φ ∈ K, ∀ Φ : X × Xf → ℂ, (∀ p, ‖Φ p‖ ≤ ‖frameBoxTest L φ p‖) →
      ∀ t : ℝ, 1 ≤ t → ‖∫ p, adelicFrameDilation σ t Φ p ∂adelicFrameMeasure σ a dx dw dy ν m‖ ≤ M := by
  obtain ⟨M, hM⟩ := frameMeasureSum_dilation_norm_bound σ a dx dw dy L ν m hσ hν hg K hK
  refine ⟨M, fun φ hφ Φ hΦ t ht => ?_⟩
  let U : Set (X × Xf) := Prod.snd ⁻¹' frameBox L
  let μ := adelicFrameMeasure σ a dx dw dy ν m
  let g := fun x => ‖frameDilation σ t φ x‖
  have hU : MeasurableSet U := by
    have hu := (RationalLattice.isCompact_isOpen_completedIntegralLattice L).2
    let : BorelSpace Bf := ⟨rfl⟩
    exact measurable_snd (hu.measurableSet.prod (hu.measurableSet.prod hu.measurableSet))
  obtain ⟨hi, h⟩ := hM φ hφ t ht
  rw [← map_restrict_adelicFrameMeasure] at hi h
  have hi' : Integrable (U.indicator (g ∘ Prod.fst)) μ :=
    (integrable_indicator_iff hU).mpr (hi.comp_aemeasurable measurable_fst.aemeasurable)
  refine (norm_integral_le_of_norm_le hi' (Filter.Eventually.of_forall ?_)).trans ?_
  swap
  · rw [integral_indicator hU]
    rw [integral_map measurable_fst.aemeasurable hi.aestronglyMeasurable] at h
    exact h
  · intro p
    have h₀ := hΦ (t • p.1, p.2)
    by_cases hp : p.2 ∈ frameBox L
    · rw [indicator_of_mem (show p ∈ U from hp)]
      rw [frameBoxTest, indicator_of_mem (show (t • p.1, p.2) ∈ Prod.snd ⁻¹' frameBox L from hp)] at h₀
      simp only [Function.comp_apply, g, frameDilation, adelicFrameDilation, norm_smul]
      exact mul_le_mul_of_nonneg_left h₀ (norm_nonneg _)
    · rw [indicator_of_notMem (show p ∉ U from hp)]
      rw [frameBoxTest, indicator_of_notMem (show (t • p.1, p.2) ∉ Prod.snd ⁻¹' frameBox L from hp),
        norm_zero] at h₀
      simp only [adelicFrameDilation, norm_smul, le_antisymm h₀ (norm_nonneg _), mul_zero, le_refl]

end Langlands.Global.WeilSiegel
