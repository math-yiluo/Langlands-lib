import Langlands.Shimura.Unitary.HarrisBallMeasure
import Langlands.Shimura.Unitary.HarrisBallOrbitIntegral
import Mathlib.Data.Matrix.Basis

/-! # The invariant ball measure in a Siegel domain -/

noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ENNReal

set_option autoImplicit false

namespace Langlands.Shimura

variable {n : ℕ}

local notation "V" => (Fin (n + 1) → ℂ)
local notation "A" => Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ
local notation "lastIndex" => Fin.last (n + 1)

/-- In homogeneous coordinates the Siegel chart changes `(z₀, z', zlast)`
to `(z₀ + zlast, z', zlast - z₀)`. -/
def harrisSiegelMatrix (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
  1 + Matrix.single 0 (Fin.last (n + 1)) 1 - Matrix.single (Fin.last (n + 1)) 0 1

private theorem zero_ne_lastIndex : (0 : Fin (n + 2)) ≠ lastIndex := by
  intro h
  have h' := congrArg Fin.val h
  simp at h'

private theorem siegelMatrix_mulVec_apply (x : Fin (n + 2) → ℂ) (i : Fin (n + 2)) :
    (harrisSiegelMatrix n *ᵥ x) i =
      x i + (if i = 0 then x lastIndex else 0) - (if i = lastIndex then x 0 else 0) := by
  simp [harrisSiegelMatrix, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.single_mulVec,
    Function.update_apply]

theorem harrisSiegelMatrix_det_ne_zero (n : ℕ) : (harrisSiegelMatrix n).det ≠ 0 := by
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y heq
  have hf (i : Fin (n + 2)) := congrFun heq i
  simp only [siegelMatrix_mulVec_apply] at hf
  have h0 := hf 0
  have hlast := hf (Fin.last (n + 1))
  simp at h0
  simp [zero_ne_lastIndex.symm] at hlast
  have hx0 : x 0 = y 0 := by linear_combination (h0 - hlast) / 2
  have hxlast : x (Fin.last (n + 1)) = y (Fin.last (n + 1)) := by
    linear_combination (h0 + hlast) / 2
  ext i
  have hi := hf i
  simp only [hx0, hxlast] at hi
  linear_combination hi

/-- Fractional Siegel coordinates `(w₀,w')` on the negative-line ball. -/
def harrisBallToSiegel (z : V) : V := harrisBallCoordinates (harrisSiegelMatrix n, z)

/-- The boundary-defining function `Re w₀ - ∑ |wᵢ|²` in Siegel coordinates. -/
def harrisSiegelHeight (w : V) : ℝ :=
  (w 0).re - ∑ i : Fin n, Complex.normSq (w i.succ)

/-- The Siegel domain where the boundary-defining function is positive. -/
def harrisSiegelSet (n : ℕ) : Set (Fin (n + 1) → ℂ) := {w | 0 < harrisSiegelHeight w}

theorem harrisSiegelHeight_continuous : Continuous (harrisSiegelHeight (n := n)) :=
  (Complex.continuous_re.comp (continuous_apply _)).sub
    (continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i.succ))

theorem isOpen_harrisSiegelSet : IsOpen (harrisSiegelSet n) :=
  isOpen_lt continuous_const harrisSiegelHeight_continuous

private theorem siegel_ballDenom (z : V) :
    ballDenom (harrisSiegelMatrix n) z = 1 - z 0 := by
  have h0 : ballColumn z (0 : Fin (n + 2)) = z 0 := ballColumn_castSucc z 0
  rw [ballDenom, siegelMatrix_mulVec_apply]
  simp [zero_ne_lastIndex.symm, h0]

theorem harrisBallToSiegel_zero (z : V) : harrisBallToSiegel z 0 = (1 + z 0) / (1 - z 0) := by
  have h0 : ballColumn z (0 : Fin (n + 2)) = z 0 := ballColumn_castSucc z 0
  rw [harrisBallToSiegel, harrisBallCoordinates_apply, siegel_ballDenom, siegelMatrix_mulVec_apply]
  simp [h0, add_comm]

theorem harrisBallToSiegel_succ (z : V) (i : Fin n) :
    harrisBallToSiegel z i.succ = z i.succ / (1 - z 0) := by
  have hi : ballColumn z i.castSucc.succ = z i.succ := ballColumn_castSucc z i.succ
  rw [harrisBallToSiegel, harrisBallCoordinates_apply, siegel_ballDenom, siegelMatrix_mulVec_apply]
  simp [hi, Fin.castSucc_ne_last]

private theorem one_sub_coord_ne_zero {z : V} (hz : z ∈ harrisNegativeBallSet (n + 1)) :
    1 - z 0 ≠ 0 := by
  intro heq
  have hz0 : z 0 = 1 := (sub_eq_zero.mp heq).symm
  have h := (normSq_le_ballNormSq z 0).trans_lt ((mem_harrisNegativeBallSet_iff z).mp hz)
  rw [hz0, Complex.normSq_one] at h
  exact (lt_irrefl _) h

theorem harrisSiegelHeight_ballToSiegel {z : V} (hz : 1 - z 0 ≠ 0) :
    harrisSiegelHeight (harrisBallToSiegel z) * Complex.normSq (1 - z 0) =
      1 - harrisBallNormSq z := by
  have hq := (Complex.normSq_pos.mpr hz).ne'
  rw [harrisSiegelHeight, harrisBallToSiegel_zero, harrisBallNormSq, Fin.sum_univ_succ,
    sub_mul, Finset.sum_mul]
  simp_rw [harrisBallToSiegel_succ, map_div₀, div_mul_cancel₀ _ hq]
  rw [Complex.div_re, add_mul, div_mul_cancel₀ _ hq, div_mul_cancel₀ _ hq]
  simp [Complex.normSq_apply]
  ring

theorem harrisBallToSiegel_mem {z : V} (hz : z ∈ harrisNegativeBallSet (n + 1)) :
    harrisBallToSiegel z ∈ harrisSiegelSet n := by
  have hq := one_sub_coord_ne_zero hz
  have h := harrisSiegelHeight_ballToSiegel hq
  change 0 < harrisSiegelHeight (harrisBallToSiegel z)
  by_contra! hle
  have hp := mul_nonpos_of_nonpos_of_nonneg hle (Complex.normSq_nonneg (1 - z 0))
  rw [h] at hp
  exact (not_le_of_gt (sub_pos.mpr ((mem_harrisNegativeBallSet_iff z).mp hz))) hp

/-- The inverse fractional coordinate map from the Siegel chart to the ball. -/
def harrisSiegelToBall (w : V) : V :=
  Fin.cons ((w 0 - 1) / (w 0 + 1)) (fun i => 2 * w i.succ / (w 0 + 1))

private theorem ballToSiegel_add_one {z : V} (hz : 1 - z 0 ≠ 0) :
    harrisBallToSiegel z 0 + 1 = 2 / (1 - z 0) := by
  rw [harrisBallToSiegel_zero]
  field_simp
  ring

private theorem harrisSiegelToBall_leftInverse {z : V} (hz : 1 - z 0 ≠ 0) :
    harrisSiegelToBall (harrisBallToSiegel z) = z := by
  ext i
  induction i using Fin.cases with
  | zero =>
    rw [harrisSiegelToBall, Fin.cons_zero, ballToSiegel_add_one hz, harrisBallToSiegel_zero]
    field_simp
    ring
  | succ i =>
    rw [harrisSiegelToBall, Fin.cons_succ, ballToSiegel_add_one hz, harrisBallToSiegel_succ]
    field_simp

private theorem one_sub_siegelToBall_zero {w : V} (hw : w 0 + 1 ≠ 0) :
    1 - harrisSiegelToBall w 0 = 2 / (w 0 + 1) := by
  rw [harrisSiegelToBall, Fin.cons_zero]
  field_simp
  ring

private theorem harrisSiegelToBall_rightInverse {w : V} (hw : w 0 + 1 ≠ 0) :
    harrisBallToSiegel (harrisSiegelToBall w) = w := by
  ext i
  induction i using Fin.cases with
  | zero =>
    rw [harrisBallToSiegel_zero, one_sub_siegelToBall_zero hw, harrisSiegelToBall, Fin.cons_zero]
    field_simp
    ring
  | succ i =>
    rw [harrisBallToSiegel_succ, one_sub_siegelToBall_zero hw, harrisSiegelToBall, Fin.cons_succ]
    field_simp

theorem harrisBallToSiegel_image :
    harrisBallToSiegel '' harrisNegativeBallSet (n + 1) = harrisSiegelSet n := by
  apply subset_antisymm (MapsTo.image_subset (fun _ hz => harrisBallToSiegel_mem hz))
  intro w hw
  have hp : 0 < harrisSiegelHeight w := hw
  have hsum : 0 ≤ ∑ i : Fin n, Complex.normSq (w i.succ) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hw0 : w 0 + 1 ≠ 0 := by
    intro heq
    have h := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at h
    unfold harrisSiegelHeight at hp
    linarith
  have hright := harrisSiegelToBall_rightInverse hw0
  have hden : 1 - harrisSiegelToBall w 0 ≠ 0 := by
    rw [one_sub_siegelToBall_zero hw0]
    exact div_ne_zero (by norm_num) hw0
  exact ⟨harrisSiegelToBall w, (mem_harrisNegativeBallSet_iff _).mpr (sub_pos.mp (by
    rw [← harrisSiegelHeight_ballToSiegel hden, hright]
    exact mul_pos hp (Complex.normSq_pos.mpr hden))), hright⟩

theorem harrisBallToSiegel_injOn : InjOn (harrisBallToSiegel (n := n))
    (harrisNegativeBallSet (n + 1)) := by
  intro x hx y hy heq
  rw [← harrisSiegelToBall_leftInverse (one_sub_coord_ne_zero hx),
    ← harrisSiegelToBall_leftInverse (one_sub_coord_ne_zero hy), heq]

private def ballProjectiveDerivative {r : ℕ}
    (a : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (z : Fin r → ℂ) :
    (Fin r → ℂ) →L[ℝ] (Fin r → ℂ) :=
  ((ballDenom a z)⁻¹ •
    LinearMap.toContinuousLinearMap (Matrix.toLin' (ballFactor a z))).restrictScalars ℝ

private theorem det_ballProjectiveDerivative {r : ℕ} {a : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}
    {z : Fin r → ℂ} (h : ballDenom a z ≠ 0) :
    (ballProjectiveDerivative a z).det =
      Complex.normSq a.det * (Complex.normSq (ballDenom a z))⁻¹ ^ (r + 1) := by
  have hJ := det_ballFactor_mul_ballDenom h
  have hdet : (ballFactor a z).det = a.det / ballDenom a z := by
    rw [← hJ, mul_div_assoc, div_self h, mul_one]
  change LinearMap.det (((ballDenom a z)⁻¹ • Matrix.toLin' (ballFactor a z)).restrictScalars ℝ) = _
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, LinearMap.det_smul,
    LinearMap.det_toLin', Module.finrank_fin_fun, map_mul, map_pow, map_inv₀, hdet, map_div₀,
    pow_succ]
  ring

/-- The pullback of Siegel Lebesgue measure weighted by the reciprocal
`(n+2)`-nd power of the Siegel height is a positive scalar multiple of the
invariant ball measure. -/
def HarrisBallSiegelMeasureStatement : Prop :=
  ∀ (n : ℕ) (f : (Fin (n + 1) → ℂ) → ℝ≥0∞), Measurable f →
    (∫⁻ w in harrisSiegelSet n, ENNReal.ofReal ((harrisSiegelHeight w)⁻¹ ^ (n + 2)) * f w) =
      ENNReal.ofReal (Complex.normSq (harrisSiegelMatrix n).det) *
        ∫⁻ z, f (harrisBallToSiegel z) ∂ballMeasure (n + 1)

theorem harrisBallSiegelMeasure : HarrisBallSiegelMeasureStatement := by
  intro n f hf
  have hder (z : Fin (n + 1) → ℂ) (hz : z ∈ harrisNegativeBallSet (n + 1)) :
      HasFDerivWithinAt harrisBallToSiegel (ballProjectiveDerivative (harrisSiegelMatrix n) z)
        (harrisNegativeBallSet (n + 1)) z :=
    (hasFDerivAt_harrisBallCoordinates_real
      (by simpa only [siegel_ballDenom] using one_sub_coord_ne_zero hz :
        ballDenom (harrisSiegelMatrix n) z ≠ 0)).hasFDerivWithinAt
  change _ = _ * ∫⁻ z, (f ∘ fun z => harrisBallCoordinates (harrisSiegelMatrix n, z)) z
    ∂ballMeasure (n + 1)
  rw [lintegral_ballMeasure (hf.comp (measurable_harrisBallCoordinates _)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← harrisBallToSiegel_image, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      measurableSet_harrisNegativeBallSet hder harrisBallToSiegel_injOn]
  apply setLIntegral_congr_fun measurableSet_harrisNegativeBallSet
  intro z hz
  have hn := one_sub_coord_ne_zero hz
  have hq := Complex.normSq_pos.mpr hn
  have hd : 0 ≤ Complex.normSq (harrisSiegelMatrix n).det := Complex.normSq_nonneg _
  have hmul : Complex.normSq (1 - z 0) * harrisSiegelHeight (harrisBallToSiegel z) =
      1 - harrisBallNormSq z := by
    rw [mul_comm, harrisSiegelHeight_ballToSiegel hn]
  change ENNReal.ofReal |(ballProjectiveDerivative (harrisSiegelMatrix n) z).det| *
      (ENNReal.ofReal ((harrisSiegelHeight (harrisBallToSiegel z))⁻¹ ^ (n + 2)) *
        f (harrisBallToSiegel z)) = _
  rw [det_ballProjectiveDerivative (by simpa only [siegel_ballDenom] using hn), siegel_ballDenom,
    abs_of_nonneg (mul_nonneg hd (pow_nonneg (inv_nonneg.mpr hq.le) _)), ← mul_assoc,
    ← ENNReal.ofReal_mul (mul_nonneg hd (pow_nonneg (inv_nonneg.mpr hq.le) _)),
    mul_assoc, ← mul_pow, ← mul_inv, hmul, ← ballDensity,
    ENNReal.ofReal_mul hd, mul_assoc]
  rfl

end Langlands.Shimura
