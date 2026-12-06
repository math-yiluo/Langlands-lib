import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # The Lebesgue fiber measures of the rank-one discriminants -/

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal Real

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

/-- The quadratic form in axial and complex coordinates. The signature `(1,1)` model
uses `ε = -1`, and the definite model uses `ε = 1`. -/
def rankOneQuadraticForm (ε : ℝ) (p : ℝ × ℂ) : ℝ :=
  p.1 ^ 2 + ε * Complex.normSq p.2

/-- A point of the discriminant level `s` in axial and angular coordinates. -/
def rankOneFiberPoint (ε s : ℝ) (p : ℝ × ℝ) : ℝ × ℂ :=
  (p.1, Complex.polarCoord.symm (Real.sqrt (ε * (s - p.1 ^ 2)), p.2))

/-- Lebesgue fiber measure in axial and angular coordinates. -/
def rankOneFiberMeasure (ε s : ℝ) : Measure (ℝ × ℂ) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.map (rankOneFiberPoint ε s)
    (volume.restrict ({x : ℝ | 0 < ε * (s - x ^ 2)} ×ˢ Ioo (-π) π))

/-- Disintegration of Lebesgue measure by the two rank-one quadratic forms. -/
def HarrisShelstadRankOneFiberStatement : Prop :=
  ∀ ε : ℝ, ε ^ 2 = 1 → ∀ f : ℝ × ℂ → ℝ≥0∞, Measurable f →
    (∫⁻ p, f p) = ∫⁻ s, ∫⁻ p, f p ∂rankOneFiberMeasure ε s

theorem continuous_rankOneFiberPoint (ε : ℝ) :
    Continuous (fun p : ℝ × (ℝ × ℝ) => rankOneFiberPoint ε p.1 p.2) := by
  simp only [rankOneFiberPoint, Complex.polarCoord_symm_apply]
  fun_prop

theorem rankOneQuadraticForm_fiberPoint (ε s : ℝ) (p : ℝ × ℝ) (hε : ε ^ 2 = 1)
    (hp : 0 ≤ ε * (s - p.1 ^ 2)) : rankOneQuadraticForm ε (rankOneFiberPoint ε s p) = s := by
  simp only [rankOneQuadraticForm, rankOneFiberPoint, Complex.normSq_eq_norm_sq,
    Complex.norm_polarCoord_symm, sq_abs, Real.sq_sqrt hp]
  calc
    p.1 ^ 2 + ε * (ε * (s - p.1 ^ 2)) = p.1 ^ 2 + ε ^ 2 * (s - p.1 ^ 2) := by ring
    _ = s := by rw [hε]; ring

private theorem continuous_polar (x : ℝ) :
    Continuous (fun p : ℝ × ℝ => (x, Complex.polarCoord.symm p)) := by
  simp only [Complex.polarCoord_symm_apply]
  fun_prop

private theorem radial_substitution (ε x : ℝ) (hε : ε ^ 2 = 1) (g : ℝ → ℝ≥0∞) :
    (∫⁻ s in {s | 0 < ε * (s - x ^ 2)}, g s) =
      ∫⁻ r in Ioi 0, ENNReal.ofReal (2 * r) * g (x ^ 2 + ε * r ^ 2) := by
  let F (r : ℝ) := x ^ 2 + ε * r ^ 2
  have hε₁ : |ε| = 1 := by
    have h := sq_eq_sq_iff_eq_or_eq_neg.mp (show ε ^ 2 = (1 : ℝ) ^ 2 by simpa using hε)
    rcases h with h | h <;> simp [h]
  have hform (r : ℝ) : ε * (F r - x ^ 2) = r ^ 2 := by
    calc
      ε * (F r - x ^ 2) = ε ^ 2 * r ^ 2 := by dsimp [F]; ring
      _ = r ^ 2 := by rw [hε, one_mul]
  have himage : F '' Ioi 0 = {s | 0 < ε * (s - x ^ 2)} := by
    ext s
    constructor
    · rintro ⟨r, hr, rfl⟩
      change 0 < ε * (F r - x ^ 2)
      rw [hform]
      exact pow_pos (show 0 < r from hr) 2
    · intro hs
      change 0 < ε * (s - x ^ 2) at hs
      refine ⟨Real.sqrt (ε * (s - x ^ 2)), Real.sqrt_pos_of_pos hs, ?_⟩
      dsimp [F]
      rw [Real.sq_sqrt hs.le, ← mul_assoc, ← pow_two, hε]
      ring
  have hinj : InjOn F (Ioi 0) := by
    intro r hr t ht h
    have hrt : r ^ 2 = t ^ 2 := by rw [← hform r, h, hform]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrt with h | h
    · exact h
    · have hr' : 0 < r := hr
      have ht' : 0 < t := ht
      linarith
  have hderiv (r : ℝ) : HasDerivAt F (ε * (2 * r)) r := by
    simpa [F] using ((hasDerivAt_pow 2 r).const_mul ε).const_add (x ^ 2)
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun r _ => (hderiv r).hasDerivWithinAt) hinj]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' : 0 ≤ r := (show 0 < r from hr).le
  change ENNReal.ofReal |ε * (2 * r)| * g (F r) = ENNReal.ofReal (2 * r) * g (F r)
  rw [abs_mul, hε₁, one_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * r)]

private theorem lintegral_axial_slice (ε x : ℝ) (hε : ε ^ 2 = 1)
    (f : ℝ × ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (x, z)) = (2 : ℝ≥0∞)⁻¹ *
      ∫⁻ s in {s | 0 < ε * (s - x ^ 2)}, ∫⁻ θ in Ioo (-π) π, f (rankOneFiberPoint ε s (x, θ)) := by
  rw [radial_substitution ε x hε, ← lintegral_const_mul' _ _ (by simp)]
  rw [← Complex.lintegral_comp_polarCoord_symm (fun z => f (x, z))]
  change (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 *
      f (x, Complex.polarCoord.symm p) ∂(volume : Measure ℝ).prod volume) = _
  have hm : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 * f (x, Complex.polarCoord.symm p)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hf.comp (continuous_polar x).measurable)
  rw [setLIntegral_prod _ hm.aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  have hsqrt : Real.sqrt (ε * (x ^ 2 + ε * r ^ 2 - x ^ 2)) = r := by
    have heq : ε * (x ^ 2 + ε * r ^ 2 - x ^ 2) = r ^ 2 := by
      calc
        ε * (x ^ 2 + ε * r ^ 2 - x ^ 2) = ε ^ 2 * r ^ 2 := by ring
        _ = r ^ 2 := by rw [hε, one_mul]
    rw [heq, Real.sqrt_sq hr'.le]
  have hθ : Measurable (fun θ : ℝ => f (x, Complex.polarCoord.symm (r, θ))) :=
    hf.comp ((continuous_polar x).comp (continuous_const.prodMk continuous_id)).measurable
  simp only [rankOneFiberPoint, hsqrt]
  rw [lintegral_const_mul _ hθ, ← mul_assoc, ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
    ENNReal.ofReal_ofNat, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

theorem harrisShelstadRankOneFiber : HarrisShelstadRankOneFiberStatement := by
  intro ε hε f hf
  let A (x s : ℝ) := ∫⁻ θ in Ioo (-π) π, f (rankOneFiberPoint ε s (x, θ))
  let K (x s : ℝ) := {y : ℝ | 0 < ε * (y - x ^ 2)}.indicator (A x) s
  have hA : Measurable (uncurry A) := by
    apply Measurable.lintegral_prod_right
    change Measurable (fun p : (ℝ × ℝ) × ℝ =>
      f (rankOneFiberPoint ε p.1.2 (p.1.1, p.2)))
    exact hf.comp ((continuous_rankOneFiberPoint ε).comp
      (continuous_fst.snd.prodMk (continuous_fst.fst.prodMk continuous_snd))).measurable
  have hK : Measurable (uncurry K) := by
    change Measurable ({p : ℝ × ℝ | 0 < ε * (p.2 - p.1 ^ 2)}.indicator (uncurry A))
    exact hA.indicator (measurableSet_lt measurable_const (by fun_prop))
  have hs (x : ℝ) : MeasurableSet {s : ℝ | 0 < ε * (s - x ^ 2)} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hx (s : ℝ) : MeasurableSet {x : ℝ | 0 < ε * (s - x ^ 2)} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hK' (s : ℝ) :
      (∫⁻ p, f p ∂rankOneFiberMeasure ε s) = (2 : ℝ≥0∞)⁻¹ * ∫⁻ x, K x s := by
    rw [rankOneFiberMeasure, lintegral_smul_measure, lintegral_map hf]
    · congr 1
      change (∫⁻ p in {x : ℝ | 0 < ε * (s - x ^ 2)} ×ˢ Ioo (-π) π,
        f (rankOneFiberPoint ε s p) ∂(volume : Measure ℝ).prod volume) = _
      have hm : Measurable (rankOneFiberPoint ε s) :=
        ((continuous_rankOneFiberPoint ε).comp (continuous_const.prodMk continuous_id)).measurable
      have hcomp : Measurable (fun p => f (rankOneFiberPoint ε s p)) := hf.comp hm
      rw [setLIntegral_prod _ hcomp.aemeasurable]
      change (∫⁻ x in {x : ℝ | 0 < ε * (s - x ^ 2)}, A x s) =
        ∫⁻ x, {x : ℝ | 0 < ε * (s - x ^ 2)}.indicator (fun x => A x s) x
      rw [lintegral_indicator (hx s)]
    · exact ((continuous_rankOneFiberPoint ε).comp
        (continuous_const.prodMk continuous_id)).measurable
  calc
    (∫⁻ p, f p) = ∫⁻ x, ∫⁻ z, f (x, z) := lintegral_prod _ hf.aemeasurable
    _ = ∫⁻ x, (2 : ℝ≥0∞)⁻¹ * ∫⁻ s, K x s := by
      apply lintegral_congr
      intro x
      rw [lintegral_axial_slice ε x hε f hf, ← lintegral_indicator (hs x)]
    _ = (2 : ℝ≥0∞)⁻¹ * ∫⁻ x, ∫⁻ s, K x s := lintegral_const_mul' (2 : ℝ≥0∞)⁻¹ _ (by simp)
    _ = (2 : ℝ≥0∞)⁻¹ * ∫⁻ s, ∫⁻ x, K x s := by
      rw [lintegral_lintegral_swap (μ := volume) (ν := volume) hK.aemeasurable]
    _ = ∫⁻ s, (2 : ℝ≥0∞)⁻¹ * ∫⁻ x, K x s :=
      (lintegral_const_mul' (2 : ℝ≥0∞)⁻¹ _ (by simp)).symm
    _ = ∫⁻ s, ∫⁻ p, f p ∂rankOneFiberMeasure ε s := lintegral_congr fun s => (hK' s).symm

end Langlands.Shimura.KottwitzReal
