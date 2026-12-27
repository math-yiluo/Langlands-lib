import Langlands.Endoscopy.EllipticSL2.RealPlane

/-! # Shear-invariant measures in the logarithmic chart -/

noncomputable section
open scoped ENNReal
open MeasureTheory MeasureTheory.Measure

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
set_option autoImplicit false

/-- Lower unipotent conjugation in signed logarithmic coordinates. -/
def shear (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + s * Real.exp p.2, p.2)

variable {ν : Measure (ℝ × ℝ)} [SFinite ν]
  (hs : ∀ s, MeasurePreserving (shear s) ν ν)

include hs in
private theorem shear_average {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂ν) = ∫⁻ p,
      (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) (-(p.1 / Real.exp p.2)) *
        (∫⁻ s, f (shear s p)) ∂ν := by
  let r := fun p : ℝ × ℝ => p.1 / Real.exp p.2
  let ψ := (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞))
  have hr : Measurable r := by unfold r; fun_prop
  have hψ : Measurable ψ := measurable_const.indicator measurableSet_Icc
  have h1 : (∫⁻ s, ψ s) = 1 := by
    rw [show ψ = (Set.Icc (0 : ℝ) 1).indicator 1 from rfl, lintegral_indicator_one measurableSet_Icc]
    simp
  let F := fun (p : ℝ × ℝ) (s : ℝ) => f p * ψ (s + -r p)
  let G := fun (p : ℝ × ℝ) (s : ℝ) => ψ (-r p) * f (shear s p)
  have hF : Measurable (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
  have hG : Measurable (Function.uncurry G) := by unfold Function.uncurry G shear; fun_prop
  have h (p : ℝ × ℝ) (s : ℝ) : F (shear s p) s = G p s := by
    have he : r (shear s p) = r p + s := by
      simp [r, shear, add_div, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
    simp only [F, G, he, show s + -(r p + s) = -r p by abel, mul_comm]
  calc
    _ = ∫⁻ p, ∫⁻ s, F p s ∂volume ∂ν := by
      apply lintegral_congr
      intro p
      unfold F
      rw [lintegral_const_mul _ (by fun_prop), lintegral_add_right_eq_self, h1, mul_one]
    _ = ∫⁻ s, ∫⁻ p, F p s ∂ν ∂volume := lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ s, ∫⁻ p, G p s ∂ν ∂volume := by
      apply lintegral_congr
      intro s
      have hm : Measurable (fun p => F p s) := by unfold F; fun_prop
      simpa only [h] using ((hs s).lintegral_comp hm).symm
    _ = ∫⁻ p, ∫⁻ s, G p s ∂volume ∂ν := (lintegral_lintegral_swap hG.aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro p
      exact lintegral_const_mul _ (show Measurable (fun s => f (shear s p)) by unfold shear; fun_prop)

include hs in
theorem horizontal_preserving (a : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ => (a, 0) + p) ν ν := by
  have hm : Measurable (fun p : ℝ × ℝ => (a, 0) + p) := by fun_prop
  refine ⟨hm, ?_⟩
  ext S hS
  let f := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hS
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS]
  change (∫⁻ p, f p ∂ν.map (fun p => (a, 0) + p)) = ∫⁻ p, f p ∂ν
  rw [lintegral_map hf hm, shear_average hs (show Measurable (fun p => f ((a, 0) + p)) from
    hf.comp hm), shear_average hs hf]
  apply lintegral_congr
  intro p
  congr 1
  refine Eq.trans ?_ (lintegral_add_left_eq_self (μ := volume) (fun s => f (shear s p))
    (a / Real.exp p.2))
  apply lintegral_congr
  intro s
  simp [shear, add_mul, div_mul_cancel₀ _ (Real.exp_pos _).ne', add_left_comm]

include hs in
theorem haar_of_shear [IsFiniteMeasureOnCompacts ν] [NeZero ν]
    (ht : ∀ t : ℝ, MeasurePreserving (fun p : ℝ × ℝ => (0, t) + p) ν ν) :
    ν.IsAddHaarMeasure := by
  have : IsAddLeftInvariant ν := by
    constructor
    rintro ⟨a,t⟩
    simpa only [Function.comp_def, ← add_assoc, Prod.mk_add_mk, add_zero, zero_add] using
      ((horizontal_preserving hs a).comp (ht t)).map_eq
  constructor

end Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
