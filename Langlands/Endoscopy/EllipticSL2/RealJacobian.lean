import Langlands.Endoscopy.EllipticSL2.RealSheets
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # The change of variables from logarithmic height to the real elliptic sheets -/

noncomputable section

open MeasureTheory

namespace Langlands.Endoscopy.EllipticSL2.RealSheets

/-- Symmetric off-diagonal coordinate for upper entry `y` and lower entry `-c/y`. -/
def vCoord (c y : ℝ) : ℝ := (y - c / y) / 2

/-- Antisymmetric off-diagonal coordinate. -/
def wCoord (c y : ℝ) : ℝ := (y + c / y) / 2

variable {c b ε y : ℝ}

theorem wCoord_sq (c : ℝ) (hy : y ≠ 0) : wCoord c y ^ 2 = vCoord c y ^ 2 + c := by
  unfold wCoord vCoord
  field_simp
  ring

theorem wCoord_eq (hc : 0 < c) (he : ε ^ 2 = 1) (hy : 0 < ε * y) :
    wCoord c y = ε * √(vCoord c y ^ 2 + c) := by
  have h0 := right_ne_zero_of_mul hy.ne'
  have hw : 0 < ε * wCoord c y := by
    have h : ε * wCoord c y = (ε * y + c / (ε * y)) / 2 := by
      unfold wCoord
      have he0 := left_ne_zero_of_mul hy.ne'
      field_simp
      linear_combination c * he
    rw [h]
    positivity
  have hs := Real.sqrt_sq hw.le
  rw [mul_pow, he, one_mul, wCoord_sq c h0] at hs
  rw [hs, ← mul_assoc, ← sq, he, one_mul]

theorem vCoord_deriv (c : ℝ) (hb : b ≠ 0) (t : ℝ) :
    HasDerivAt (fun u => vCoord c (b * Real.exp u)) (wCoord c (b * Real.exp t)) t := by
  have h := (Real.hasDerivAt_exp t).const_mul b
  have hn : b * Real.exp t ≠ 0 := mul_ne_zero hb (Real.exp_pos _).ne'
  convert (h.sub ((hasDerivAt_const t c).div h hn)).div_const 2 using 1
  · rfl
  unfold wCoord
  field_simp
  ring

theorem vCoord_bijective (hc : 0 < c) (he : ε ^ 2 = 1) (hb : 0 < ε * b) :
    Function.Bijective (fun t => vCoord c (b * Real.exp t)) := by
  have hb0 := right_ne_zero_of_mul hb.ne'
  have hw (t : ℝ) := wCoord_eq hc he (y := b * Real.exp t)
    (by rw [← mul_assoc]; exact mul_pos hb (Real.exp_pos _))
  constructor
  · intro t u h
    dsimp only at h
    have h' : wCoord c (b * Real.exp t) = wCoord c (b * Real.exp u) := by
      rw [hw, hw, h]
    apply Real.exp_injective
    apply mul_left_cancel₀ hb0
    unfold wCoord at h'
    dsimp only [vCoord] at h
    linarith
  · intro v
    let y := v + ε * √(v ^ 2 + c)
    have hs := Real.sq_sqrt (show 0 ≤ v ^ 2 + c by positivity)
    have hl : -ε * v < √(v ^ 2 + c) := by
      have h : (-ε * v) ^ 2 = v ^ 2 := by rw [mul_pow, neg_sq, he, one_mul]
      nlinarith [Real.sqrt_nonneg (v ^ 2 + c)]
    have hy : 0 < ε * y := by
      unfold y
      rw [mul_add, ← mul_assoc, ← sq, he, one_mul]
      linarith
    have hp : 0 < y / b := by
      rw [← mul_div_mul_left y b (left_ne_zero_of_mul hb.ne')]
      exact div_pos hy hb
    refine ⟨Real.log (y / b), ?_⟩
    dsimp only
    rw [Real.exp_log hp, mul_div_cancel₀ _ hb0]
    have hy0 := right_ne_zero_of_mul hy.ne'
    unfold vCoord
    field_simp
    have h : (ε * √(v ^ 2 + c)) ^ 2 = v ^ 2 + c := by rw [mul_pow, he, hs, one_mul]
    unfold y
    nlinarith

/-- The absolute derivative is `|w|`, which cancels the weight on either sheet. -/
theorem integral_height (hc : 0 < c) (he : ε ^ 2 = 1) (hb : 0 < ε * b)
    (f : ℝ → ℝ → ℂ) :
    (∫ t, f (vCoord c (b * Real.exp t)) (wCoord c (b * Real.exp t))) =
      ∫ v, (√(v ^ 2 + c))⁻¹ • f v (ε * √(v ^ 2 + c)) := by
  have hbij := vCoord_bijective hc he hb
  have h := integral_image_eq_integral_abs_deriv_smul (s := Set.univ) .univ
    (fun t _ => (vCoord_deriv c (right_ne_zero_of_mul hb.ne') t).hasDerivWithinAt)
    hbij.1.injOn (fun v => (√(v ^ 2 + c))⁻¹ • f v (ε * √(v ^ 2 + c)))
  rw [Set.image_univ_of_surjective hbij.2, setIntegral_univ, setIntegral_univ] at h
  rw [h]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  have hn : b * Real.exp t ≠ 0 := mul_ne_zero (right_ne_zero_of_mul hb.ne') (Real.exp_pos _).ne'
  have hw : 0 < ε * (b * Real.exp t) := by rw [← mul_assoc]; exact mul_pos hb (Real.exp_pos _)
  dsimp only
  rw [show |wCoord c (b * Real.exp t)| = √(vCoord c (b * Real.exp t) ^ 2 + c) by
        rw [← wCoord_sq c hn, Real.sqrt_sq_eq_abs],
    smul_inv_smul₀ (by positivity : √(vCoord c (b * Real.exp t) ^ 2 + c) ≠ 0), wCoord_eq hc he hw]

/-- A matrix test in the plane variables `(A, log Y)` for `a + bη`. -/
def planeTest (d : ℝ) (f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) (z p : ℝ × ℝ) : ℂ :=
  let x := z.2 * p.1
  let y := z.2 * Real.exp p.2
  let c := x ^ 2 - d * z.2 ^ 2
  f ((z.1, wCoord c y), (x, vCoord c y))

variable {d : ℝ} {f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ} {z : ℝ × ℝ}

theorem planeTest_continuous (hf : Continuous f) (hb : z.2 ≠ 0) :
    Continuous (planeTest d f z) := by
  unfold planeTest wCoord vCoord
  dsimp only
  fun_prop (disch := intro; exact mul_ne_zero hb (Real.exp_pos _).ne')

theorem integral_planeTest (hd : d < 0) (hf : Continuous f) (hc : HasCompactSupport f)
    (he : ε ^ 2 = 1) (hb : 0 < ε * z.2) (hi : Integrable (planeTest d f z)) :
    (∫ p, planeTest d f z p) = |z.2|⁻¹ • ∫ y, sheet d ε f z y := by
  have h0 := right_ne_zero_of_mul hb.ne'
  have hs := sheet_integrable hf hc hd h0 ε
  have h (A : ℝ) : (∫ t, planeTest d f z (A,t)) = ∫ v, sheet d ε f z (z.2 * A,v) := by
    have hp : 0 < (z.2 * A) ^ 2 - d * z.2 ^ 2 :=
      sub_pos.mpr ((mul_neg_of_neg_of_pos hd (sq_pos_of_ne_zero h0)).trans_le (sq_nonneg _))
    have hq (v : ℝ) : radicand d (z,z.2 * A,v) = v ^ 2 + ((z.2 * A) ^ 2 - d * z.2 ^ 2) := by
      unfold radicand; dsimp; ring
    simp only [sheet, hq]
    exact integral_height hp he hb (fun v w => f ((z.1,w),(z.2 * A,v)))
  calc
    _ = ∫ A, ∫ t, planeTest d f z (A,t) := integral_prod _ hi
    _ = ∫ A, ∫ v, sheet d ε f z (z.2 * A,v) := by simp_rw [h]
    _ = |z.2|⁻¹ • ∫ x, ∫ v, sheet d ε f z (x,v) := by
      rw [← abs_inv]
      exact Measure.integral_comp_mul_left (fun x => ∫ v, sheet d ε f z (x,v)) _
    _ = _ := congrArg (fun w : ℂ => |z.2|⁻¹ • w) (integral_prod _ hs).symm

end Langlands.Endoscopy.EllipticSL2.RealSheets
