import Langlands.Shimura.Unitary.HarrisBallBoundaryIntegrability
import Langlands.Shimura.Unitary.HarrisBoundarySphereMoment

/-! # Integrability of the rank-one spherical profile on the ball -/

set_option autoImplicit false
set_option quotPrecheck false

noncomputable section

namespace Langlands.Shimura

open MeasureTheory Metric Set
open scoped ENNReal

variable {r : ℕ}

local notation "S" => sphere (0 : EuclideanSpace ℂ (Fin r)) 1

/-- The boundary average of the square root of the Poisson kernel at a
point of the complex ball, with the polar sphere measure. -/
def harrisBallSphericalProfile (i : Fin r) (z : Fin r → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (ballBoundaryPower ((r : ℝ) / 2) z) *
    ∫⁻ v : S, (ENNReal.ofReal ‖(Real.sqrt (harrisBallNormSq z) : ℂ) * v.val i - 1‖) ^ (-(r : ℝ))
      ∂harrisBoundarySphereMeasure r

theorem measurable_harrisBallSphericalProfile (i : Fin r) :
    Measurable (harrisBallSphericalProfile i) := by
  have hradius : Continuous (fun z : Fin r → ℂ => Real.sqrt (harrisBallNormSq z)) :=
    Real.continuous_sqrt.comp continuous_harrisBallNormSq
  have hcoord : Continuous (fun v : S => v.val i) :=
    (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  have hdenom : Continuous (fun x : (Fin r → ℂ) × S =>
      ‖(Real.sqrt (harrisBallNormSq x.1) : ℂ) * x.2.val i - 1‖) :=
    (((Complex.continuous_ofReal.comp (hradius.comp continuous_fst)).mul
      (hcoord.comp continuous_snd)).sub continuous_const).norm
  have hm : Measurable (Function.uncurry fun (z : Fin r → ℂ) (v : S) =>
      (ENNReal.ofReal ‖(Real.sqrt (harrisBallNormSq z) : ℂ) * v.val i - 1‖) ^ (-(r : ℝ))) :=
    ENNReal.continuous_rpow_const.measurable.comp
      (ENNReal.continuous_ofReal.measurable.comp hdenom.measurable)
  exact (measurable_ballBoundaryPower _).ennreal_ofReal.mul hm.lintegral_prod_right

private theorem ofReal_ballBoundaryPower (q : ℝ) {z : Fin r → ℂ}
    (hz : z ∈ harrisNegativeBallSet r) :
    ENNReal.ofReal (ballBoundaryPower q z) = (ENNReal.ofReal (1 - harrisBallNormSq z)) ^ q := by
  rw [ballBoundaryPower_eq_rpow q hz]
  exact (ENNReal.ofReal_rpow_of_pos (show 0 < 1 - harrisBallNormSq z from sub_pos.mpr hz)).symm

private theorem gap_rpow_le_ofReal_ballBoundary {b c : ℝ} (hc : 0 ≤ c) :
    (ENNReal.ofReal (1 - b)) ^ (-c) ≤
      (2 : ℝ≥0∞) ^ c * (ENNReal.ofReal (1 - b ^ 2)) ^ (-c) := by
  have h : 1 - b ^ 2 ≤ 2 * (1 - b) := by nlinarith [sq_nonneg (1 - b)]
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_comm] at he
  have hgap := (ENNReal.div_le_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by finiteness)).mpr he
  rw [ENNReal.rpow_neg (ENNReal.ofReal (1 - b))]
  refine (ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hgap hc)).trans_eq ?_
  have hf : (2 : ℝ≥0∞) ^ c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hc (by finiteness)
  have hn : (2 : ℝ≥0∞) ^ c ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by finiteness)).ne'
  rw [ENNReal.div_rpow_of_nonneg _ _ hc, ENNReal.inv_div (Or.inl hf) (Or.inl hn),
    div_eq_mul_inv, ← ENNReal.rpow_neg]

private theorem harrisBallSphericalProfile_le (i : Fin r) {s : ℝ} (hs : 0 < s) (hsr : s < r)
    {z : Fin r → ℂ} (hz : z ∈ harrisNegativeBallSet r) :
    harrisBallSphericalProfile i z ≤
      ((2 : ℝ≥0∞) ^ (r : ℝ) * harrisBoundaryCoordinateMoment i s) *
        ENNReal.ofReal (ballBoundaryPower (s - (r : ℝ) / 2) z) := by
  let b := Real.sqrt (harrisBallNormSq z)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hbs : b ^ 2 = harrisBallNormSq z := Real.sq_sqrt (harrisBallNormSq_nonneg z)
  have hz' : harrisBallNormSq z < 1 := hz
  have hb1 : b < 1 := by nlinarith
  let Q := ENNReal.ofReal (1 - harrisBallNormSq z)
  let M := harrisBoundaryCoordinateMoment i s
  have hQ0 : Q ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hz')).ne'
  have hQf : Q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hreal : (ENNReal.ofReal (1 - b)) ^ (s - (r : ℝ)) ≤
      (2 : ℝ≥0∞) ^ ((r : ℝ) - s) * Q ^ (s - (r : ℝ)) := by
    rw [show s - (r : ℝ) = -((r : ℝ) - s) from by ring]
    have h := gap_rpow_le_ofReal_ballBoundary (b := b) (sub_nonneg.mpr hsr.le)
    rwa [hbs] at h
  unfold harrisBallSphericalProfile
  rw [ofReal_ballBoundaryPower _ hz, ofReal_ballBoundaryPower _ hz]
  change Q ^ ((r : ℝ) / 2) * (∫⁻ v : S, (ENNReal.ofReal ‖(b : ℂ) * v.val i - 1‖) ^ (-(r : ℝ))
    ∂harrisBoundarySphereMeasure r) ≤ (2 ^ (r : ℝ) * M) * Q ^ (s - (r : ℝ) / 2)
  calc
    _ ≤ Q ^ ((r : ℝ) / 2) * (((ENNReal.ofReal (1 - b)) ^ (s - (r : ℝ)) * 2 ^ s) * M) := by
      gcongr
      exact lintegral_boundaryDenominator_le i hs hsr hb hb1
    _ ≤ Q ^ ((r : ℝ) / 2) * (((2 ^ ((r : ℝ) - s) * Q ^ (s - (r : ℝ))) * 2 ^ s) * M) := by gcongr
    _ = (2 ^ ((r : ℝ) - s) * 2 ^ s) * M * (Q ^ ((r : ℝ) / 2) * Q ^ (s - (r : ℝ))) := by ac_rfl
    _ = _ := by
      rw [← ENNReal.rpow_add _ _ hQ0 hQf, ← ENNReal.rpow_add _ _ (by norm_num) (by finiteness)]
      rw [show (r : ℝ) - s + s = r from by ring,
        show (r : ℝ) / 2 + (s - r) = s - r / 2 from by ring]

/-- The rank-one ball spherical profile has a finite `p`-th moment for
every real exponent `p > 2`. -/
theorem lintegral_harrisBallSphericalProfile_rpow_lt_top (i : Fin r) {p : ℝ} (hp : 2 < p) :
    (∫⁻ z, harrisBallSphericalProfile i z ^ p ∂ballMeasure r) < ⊤ := by
  have hr : 0 < r := Nat.zero_lt_of_lt i.isLt
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hp0 : 0 < p := by linarith
  let α : ℝ := (r : ℝ) / 4 + r / (2 * p)
  let s : ℝ := α + (r : ℝ) / 2
  have hα : 0 < α := by dsimp [α]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hαr : α < (r : ℝ) / 2 := by
    have h : (r : ℝ) / (2 * p) < (r : ℝ) / 4 := div_lt_div_of_pos_left hr' (by norm_num) (by linarith)
    dsimp [α]
    linarith
  have hsr : s < r := by dsimp [s]; linarith
  have hqp : (r : ℝ) < p * α := by
    have he : p * ((r : ℝ) / (2 * p)) = (r : ℝ) / 2 := by field_simp [hp0.ne']
    dsimp [α]
    rw [mul_add, he]
    nlinarith [mul_pos (sub_pos.mpr hp) hr']
  let M := (2 : ℝ≥0∞) ^ (r : ℝ) * harrisBoundaryCoordinateMoment i s
  have hM : M < ⊤ := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg _) (by finiteness))
    (harrisBoundaryCoordinateMoment_lt_top i hs hsr)
  have hbound : ∀ᵐ z ∂ballMeasure r,
      harrisBallSphericalProfile i z ^ p ≤ M ^ p * ENNReal.ofReal (ballBoundaryPower (p * α) z) := by
    filter_upwards [show ∀ᵐ z ∂ballMeasure r, z ∈ harrisNegativeBallSet r from
      ae_iff.mpr ballMeasure_compl] with z hz
    have he : s - (r : ℝ) / 2 = α := by dsimp [s]; ring
    have h := harrisBallSphericalProfile_le i hs hsr hz
    rw [he] at h
    refine (ENNReal.rpow_le_rpow h hp0.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ofReal_ballBoundaryPower _ hz,
      ofReal_ballBoundaryPower _ hz, ← ENNReal.rpow_mul, mul_comm α p]
  refine (lintegral_mono_ae hbound).trans_lt ?_
  rw [lintegral_const_mul _ (measurable_ballBoundaryPower (p * α)).ennreal_ofReal]
  have hi := integrable_ballBoundaryPower hr hqp
  have hn : 0 ≤ᵐ[ballMeasure r] ballBoundaryPower (p * α) :=
    Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le hM.ne)
    ((hasFiniteIntegral_iff_ofReal hn).mp hi.hasFiniteIntegral)

end Langlands.Shimura
