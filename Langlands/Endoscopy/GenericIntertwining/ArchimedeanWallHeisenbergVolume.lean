import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergChart
import Mathlib.Analysis.Complex.Isometry

/-! # Product volume in Heisenberg coordinates -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.Archimedean.RealSwapLandingRankOne Langlands.Archimedean.RealBlockFourierFinite
open _root_.MeasureTheory Set
open scoped Real ComplexConjugate NNReal ENNReal

private theorem measurable_density : Measurable (fun x => (jac x : ℝ≥0∞)) :=
  measurable_jac.coe_nnreal_ennreal

private theorem rotate (T : ℝ → ℂ ≃ₗᵢ[ℝ] ℂ)
    (h : Measurable (fun x : ℂ × ℝ => T x.2 x.1)) :
    MeasurePreserving (fun x : ℂ × ℝ => (T x.2 x.1, x.2)) angleMeasure angleMeasure := by
  have hm := h.prodMk measurable_snd
  refine ⟨hm, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have hv : Measurable (fun x : ℂ × ℝ => f (T x.2 x.1, x.2)) := hf.comp hm
  rw [lintegral_map hf hm, angleMeasure, lintegral_withDensity_eq_lintegral_mul _
    measurable_density hv, lintegral_withDensity_eq_lintegral_mul _ measurable_density hf,
    reference, lintegral_prod_symm' _ (measurable_density.mul hv),
    lintegral_prod_symm' _ (measurable_density.mul hf)]
  apply lintegral_congr
  intro θ
  have ht := (T θ).measurePreserving.lintegral_comp
    ((measurable_density.mul hf).comp (measurable_id.prodMk (measurable_const (a := θ))))
  simpa only [Function.comp_apply, id_eq, Pi.mul_apply, jac, LinearIsometryEquiv.norm_map] using ht

/-- The central real coordinate in terms of the planar radius and angle. -/
def center (x : ℂ × ℝ) : ℝ := (1 + ‖x.1‖ ^ 2) * cotan x.2

theorem measurable_center : Measurable center := by
  unfold center cotan
  fun_prop

private theorem central (z : ℂ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ θ in Ioo 0 π, (jac (z, θ) : ℝ≥0∞) * f (center (z, θ))) = 4 * ∫⁻ t, f t := by
  let r := 1 + ‖z‖ ^ 2
  have hr : 0 < r := by unfold r; positivity
  have hi : InjOn (fun θ => center (z, θ)) (Ioo 0 π) := by
    intro x hx y hy h
    exact cotan_injOn hx hy (mul_left_cancel₀ hr.ne' h)
  have he : (fun θ => center (z, θ)) '' Ioo 0 π = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨θ, hθ, ht⟩ := show t / r ∈ cotan '' Ioo 0 π by rw [cotan_image]; trivial
    exact ⟨θ, hθ, by change r * cotan θ = t; rw [ht, mul_div_cancel₀ _ hr.ne']⟩
  have hd (θ : ℝ) (hθ : θ ∈ Ioo 0 π) : HasDerivWithinAt (fun θ => center (z, θ))
      (r * -(Real.sin θ ^ 2)⁻¹) (Ioo 0 π) θ :=
    ((hasDerivAt_cotan (sin_pos_of_mem_Ioo hθ).ne').const_mul r).hasDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hi f
  rw [he, Measure.restrict_univ] at h
  rw [h, ← lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_congr
  intro θ
  rw [← mul_assoc, abs_mul, abs_neg, abs_of_pos hr, abs_of_nonneg (by positivity :
    0 ≤ (Real.sin θ ^ 2)⁻¹), ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  rw [← ENNReal.ofReal_coe_nnreal]
  simp only [jac, r, div_eq_mul_inv, mul_assoc]
  rfl

private theorem central_map :
    angleMeasure.map (fun x => (x.1, center x)) = (4 : ℝ≥0∞) • (volume.prod volume) := by
  have hm := measurable_fst.prodMk measurable_center
  apply Measure.ext_of_lintegral
  intro f hf
  have hv : Measurable (fun x : ℂ × ℝ => f (x.1, center x)) := hf.comp hm
  rw [lintegral_map hf hm, angleMeasure, lintegral_withDensity_eq_lintegral_mul _
    measurable_density hv, reference, lintegral_prod _ (measurable_density.mul
    hv).aemeasurable, lintegral_smul_measure, lintegral_prod _ hf.aemeasurable,
    smul_eq_mul, ← lintegral_const_mul' _ _ (by norm_num)]
  exact lintegral_congr fun z => central z (fun t => f (z,t))

private theorem dilate :
    MeasurePreserving (Prod.map ((2 : ℝ) • ·) id : ℂ × ℝ → ℂ × ℝ)
      ((4 : ℝ≥0∞) • (volume.prod volume)) (volume.prod volume) := by
  refine ⟨by fun_prop, ?_⟩
  rw [Measure.map_smul _ (by fun_prop), ← Measure.map_prod_map _ _ (by fun_prop) measurable_id,
    Measure.map_id, Measure.map_addHaar_smul _ two_ne_zero, Complex.finrank_real_complex,
    Measure.prod_smul_left, smul_smul]
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- Coordinates in a real basis of the plane and center. The plane can be turned or
reflected separately at each angle. -/
def coordinates (T : ℝ → ℂ ≃ₗᵢ[ℝ] ℂ) (x : ℂ × ℝ) : ℂ × ℝ :=
  ((2 : ℝ) • T x.2 x.1, center x)

theorem coordinates_volume (T : ℝ → ℂ ≃ₗᵢ[ℝ] ℂ)
    (h : Measurable (fun x : ℂ × ℝ => T x.2 x.1)) :
    MeasurePreserving (coordinates T) angleMeasure (volume.prod volume) := by
  have hc : MeasurePreserving (fun x : ℂ × ℝ => (x.1, center x)) angleMeasure
      ((4 : ℝ≥0∞) • (volume.prod volume)) := ⟨measurable_fst.prodMk measurable_center, central_map⟩
  have he : coordinates T = (Prod.map ((2 : ℝ) • ·) id : ℂ × ℝ → ℂ × ℝ) ∘
      ((fun x : ℂ × ℝ => (x.1, center x)) ∘ fun x : ℂ × ℝ => (T x.2 x.1, x.2)) := by
    funext x
    simp [coordinates, center]
  rw [he]
  exact dilate.comp (hc.comp (rotate T h))

/-- Complex conjugation followed by the rotation through twice the negative centered angle. -/
def reflection (θ : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  Complex.conjLIE.trans (rotation ⟨expMode (-2) (θ - π / 2), by
    apply mem_sphere_zero_iff_norm.mpr
    simp [expMode, Complex.norm_exp, Complex.mul_re]⟩)

theorem reflection_apply (θ : ℝ) (z : ℂ) :
    reflection θ z = expMode (-2) (θ - π / 2) * conj z := rfl

theorem reflection_volume :
    MeasurePreserving (coordinates reflection) angleMeasure (volume.prod volume) := by
  apply coordinates_volume
  simp only [reflection_apply]
  exact (((continuous_expMode _).comp (continuous_snd.sub continuous_const)).mul
    (Complex.continuous_conj.comp continuous_fst)).measurable

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
