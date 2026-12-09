import Langlands.Shimura.Unitary.HarrisBallBoostAdjoint
import Langlands.Shimura.Unitary.HarrisBallCoefficientHeightDecay
import Langlands.Shimura.Unitary.HarrisBallSphericalWeight

/-! # Inversion and boost decay of the Harris spherical weight -/

noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "m" => r + 1
local notation "S" => HarrisBallBoundary m
local notation "G" => HarrisUnitaryGroup (r + 2) I d
local notation "a" => harrisBallBoost I d r
local notation "σ" => harrisBallBoundaryProbability r

private theorem harrisBallBoundaryDenom_boost (t : ℝ) (z : S) :
    harrisBallBoundaryDenom (a t) z = (Real.sinh t : ℂ) * z.val 0 + (Real.cosh t : ℂ) := by
  have hl (i : Fin m) : (harrisUnitaryMatrix (a t) d) (Fin.last m) i.castSucc =
      if i = 0 then (Real.sinh t : ℂ) else 0 := by
    rw [harrisBallBoost_matrix_distinguished]
    have hi : (0 : Fin (r + 2)) = i.castSucc ↔ i = 0 := by
      change (0 : Fin m).castSucc = i.castSucc ↔ i = 0
      rw [Fin.castSucc_inj, eq_comm]
    simp [(Fin.castSucc_ne_last i).symm, single_apply, hi]
  have hll : (harrisUnitaryMatrix (a t) d) (Fin.last m) (Fin.last m) = (Real.cosh t : ℂ) := by
    rw [harrisBallBoost_matrix_distinguished]
    simp [(harrisWitt_indices_ne r).symm]
  change ballDenom (harrisUnitaryMatrix (a t) d) z.val.ofLp = _
  rw [ballDenom_eq, hll]
  simp [hl, ite_mul]

private def boundaryNegation (r : ℕ) : Langlands.Archimedean.unitaryCompact ℂ (r + 1) := by
  let U : Matrix.unitaryGroup (Fin (r + 1)) ℂ :=
    ⟨-1, Matrix.mem_unitaryGroup_iff.mpr (by simp)⟩
  exact ⟨Unitary.toUnits U, U.property⟩

open private boundaryMatrix from Langlands.Shimura.Unitary.HarrisBoundarySphereHaar in
private theorem boundaryNegation_apply (z : S) (i : Fin m) :
    (harrisBoundaryRotate (boundaryNegation r) z).val i = -z.val i := by
  rw [harrisBoundaryRotate_val]
  change (z.val.ofLp ᵥ* (-(1 : Matrix (Fin m) (Fin m) ℂ))) i = _
  rw [vecMul_neg, vecMul_one]
  rfl

open private continuous_harrisBallBoundaryPower_fixed from Langlands.Shimura.Unitary.HarrisBallSphericalWeight in
private theorem harrisBallSphericalWeight_boost_neg (s t : ℝ) :
    harrisBallSphericalWeight s (a (-t)) = harrisBallSphericalWeight s (a t) := by
  let F (z : S) := ENNReal.ofReal (harrisBallBoundaryPower s (a t) z)
  have hF : Measurable F :=
    (ENNReal.continuous_ofReal.comp (continuous_harrisBallBoundaryPower_fixed s (a t))).measurable
  have hk (z : S) :
      harrisBallBoundaryDenom (a (-t)) z =
        harrisBallBoundaryDenom (a t) (harrisBoundaryRotate (boundaryNegation r) z) := by
    rw [harrisBallBoundaryDenom_boost, harrisBallBoundaryDenom_boost, boundaryNegation_apply,
      Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg, neg_mul, mul_neg]
  have hpres := measurePreserving_harrisBoundaryRotate (boundaryNegation r)
  simp only [harrisBallSphericalWeight_eq_lintegral, harrisBallBoundaryPower, hk]
  change (∫⁻ z, F (harrisBoundaryRotate (boundaryNegation r) z) ∂σ) = ∫⁻ z, F z ∂σ
  simp only [harrisBallBoundaryProbability, lintegral_smul_measure, hpres.lintegral_comp hF]

open private exists_mul_boost_mul from Langlands.Shimura.Unitary.HarrisBallCoefficientHeightDecay in
/-- The spherical weight is invariant under inversion. -/
theorem harrisBallSphericalWeight_inv (s : ℝ) (g : G) :
    harrisBallSphericalWeight s g⁻¹ = harrisBallSphericalWeight s g := by
  obtain ⟨k₁, k₂, hk⟩ := exists_mul_boost_mul g
  let t := harrisBallRadius (g • harrisBallOrigin m)
  have hg : g = k₁.val * a t * k₂.val := hk
  calc
    _ = harrisBallSphericalWeight s ((k₁.val * a t * k₂.val)⁻¹) :=
      congrArg (fun x : G => harrisBallSphericalWeight s x⁻¹) hg
    _ = harrisBallSphericalWeight s (a (-t)) := by
      rw [_root_.mul_inv_rev, _root_.mul_inv_rev, ← mul_assoc, ← harrisBallBoost_neg]
      exact (harrisBallSphericalWeight_mul_compact s _ k₁⁻¹).trans
        (harrisBallSphericalWeight_compact_mul s k₂⁻¹ _)
    _ = harrisBallSphericalWeight s (a t) := harrisBallSphericalWeight_boost_neg (I := I) (d := d) s t
    _ = _ := by
      rw [hg, harrisBallSphericalWeight_mul_compact s _ k₂,
        harrisBallSphericalWeight_compact_mul s k₁]

private theorem boostDenominator_lower {t : ℝ} (ht : 0 ≤ t) (z : S) :
    Real.exp t / 4 * ‖z.val 0 - 1‖ ≤ ‖harrisBallBoundaryDenom (a (-t)) z‖ := by
  let c := Real.cosh t
  let b := Real.sinh t
  let v := z.val 0
  have hc : 0 < c := Real.cosh_pos t
  have hb : 0 ≤ b := Real.sinh_nonneg_iff.mpr ht
  have hcb : 0 < c - b := by
    simpa only [c, b, Real.cosh_sub_sinh] using Real.exp_pos (-t)
  have hv : ‖v‖ ≤ 1 :=
    (PiLp.norm_apply_le z.val 0).trans_eq (mem_sphere_zero_iff_norm.mp z.property)
  have hscale {q : ℝ} (hq : 0 ≤ q) : ‖(q : ℂ) * v‖ ≤ q := by
    rw [norm_mul, Complex.norm_of_nonneg hq]
    exact mul_le_of_le_one_right hq hv
  have hgap : c - b ≤ ‖(c : ℂ) - (b : ℂ) * v‖ := by
    have h := norm_sub_norm_le (c : ℂ) ((b : ℂ) * v)
    rw [Complex.norm_of_nonneg hc.le] at h
    exact (sub_le_sub_left (hscale hb) _).trans h
  have hdist : c * ‖v - 1‖ ≤ 2 * ‖(c : ℂ) - (b : ℂ) * v‖ := by
    calc
      _ = ‖((c : ℂ) - (b : ℂ) * v) - ((c - b : ℝ) : ℂ) * v‖ := by
        rw [show (c : ℂ) - (b : ℂ) * v - ((c - b : ℝ) : ℂ) * v = (c : ℂ) * (1 - v) by
          push_cast; ring]
        rw [norm_mul, Complex.norm_of_nonneg hc.le, norm_sub_rev]
      _ ≤ ‖(c : ℂ) - (b : ℂ) * v‖ + ‖((c - b : ℝ) : ℂ) * v‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [(hscale hcb.le).trans hgap]
  have he : Real.exp t / 2 ≤ c := by
    rw [show c = (Real.exp t + Real.exp (-t)) / 2 from Real.cosh_eq t]
    linarith [Real.exp_pos (-t)]
  rw [harrisBallBoundaryDenom_boost, Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg,
    neg_mul, neg_add_eq_sub]
  change Real.exp t / 4 * ‖v - 1‖ ≤ ‖(c : ℂ) - (b : ℂ) * v‖
  linarith [mul_le_mul_of_nonneg_right he (norm_nonneg (v - 1))]

/-- Inverse boundary moments give any spherical decay exponent strictly below `r + 1`. -/
def HarrisBallSphericalDecayStatement : Prop :=
  ∀ s : ℝ, 0 < s → s < (r : ℝ) + 1 →
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ t : ℝ, 0 ≤ t →
      harrisBallSphericalWeight s (a t) ≤ B * ENNReal.ofReal (Real.exp (-s * t))

open private harrisBoundarySphereMass_ne_zero from Langlands.Shimura.Unitary.HarrisBallSphericalWeight in
theorem harrisBallSphericalDecay : HarrisBallSphericalDecayStatement (r := r) (I := I) (d := d) := by
  intro s hs hsm
  let F (z : S) := (ENNReal.ofReal ‖z.val 0 - 1‖) ^ (-s)
  have hF : Measurable F := ENNReal.continuous_rpow_const.measurable.comp <|
    ENNReal.continuous_ofReal.measurable.comp <|
      ((((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).sub continuous_const).norm).measurable
  have hFtop : (∫⁻ z, F z ∂σ) < ⊤ := by
    rw [harrisBallBoundaryProbability, lintegral_smul_measure]
    exact ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (harrisBoundarySphereMass_ne_zero r)))
      (harrisBoundaryCoordinateMoment_lt_top (0 : Fin m) hs (by push_cast; exact hsm))
  refine ⟨ENNReal.ofReal ((1 / 4 : ℝ) ^ (-s)) * (∫⁻ z, F z ∂σ),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFtop, ?_⟩
  intro t ht
  rw [← harrisBallSphericalWeight_boost_neg s t, harrisBallSphericalWeight_eq_lintegral]
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal ((Real.exp t / 4) ^ (-s)) * F z ∂σ := by
      refine lintegral_mono fun z => ?_
      have h := ENNReal.ofReal_le_ofReal (boostDenominator_lower (I := I) (d := d) ht z)
      have hpos : 0 < Real.exp t / 4 := by positivity
      have hdenom := norm_pos_iff.mpr (harrisBallBoundaryDenom_ne_zero (a (-t)) z)
      rw [harrisBallBoundaryPower, ← ENNReal.ofReal_rpow_of_pos hdenom,
        ← ENNReal.ofReal_rpow_of_pos hpos, ← ENNReal.mul_rpow_of_ne_top
          ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hpos.le]
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow h hs.le)
    _ = _ := by
      rw [lintegral_const_mul _ hF, div_eq_mul_inv, Real.mul_rpow (Real.exp_pos t).le (by norm_num),
        ← Real.exp_mul, mul_comm t (-s), ENNReal.ofReal_mul (Real.exp_pos _).le]
      norm_num only [one_div]
      ac_rfl

end Langlands.Shimura
