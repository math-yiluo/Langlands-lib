import Langlands.Shimura.Unitary.HarrisBallPolarIntegral
import Langlands.Shimura.Unitary.HarrisUnitaryBallOrbitMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # An integrable radial weight on the Harris unitary group -/

noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.Shimura

/-- In the signature `(r, 1)` ball, this weight cancels the growth of the radial
Haar density and leaves an integrable inverse square in the split coordinate. -/
def harrisBallEllipticWeight (r : ℕ) (s : ℝ) : ℝ :=
  ((max 1 s) ^ (2 * r) * (1 + Real.log (max 1 s)) ^ 2)⁻¹

theorem harrisBallEllipticWeight_nonneg (r : ℕ) (s : ℝ) :
    0 ≤ harrisBallEllipticWeight r s :=
  inv_nonneg.mpr (mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) (sq_nonneg _))

theorem continuous_harrisBallEllipticWeight (r : ℕ) : Continuous (harrisBallEllipticWeight r) := by
  have h (s : ℝ) : 0 < max (1 : ℝ) s := zero_lt_one.trans_le (le_max_left _ _)
  have hlog (s : ℝ) : 0 ≤ Real.log (max 1 s) := Real.log_nonneg (le_max_left _ _)
  exact (((continuous_const.max continuous_id).pow _).mul
    ((continuous_const.add ((continuous_const.max continuous_id).log
      fun s => (h s).ne')).pow _)).inv₀ (fun s =>
        (mul_pos (pow_pos (h s) _) (sq_pos_of_pos (by
          change 0 < 1 + Real.log (max 1 s)
          linarith [hlog s]))).ne')

private theorem integrable_radial_elliptic_weight {r : ℕ} (hr : 0 < r) :
    Integrable (fun t => harrisBallEllipticWeight r (Real.cosh t)) (harrisBallRadialMeasure r) := by
  have hF := (continuous_harrisBallEllipticWeight r).comp Real.continuous_cosh
  have hD : Continuous (harrisBallRadialDensity r) := by
    unfold harrisBallRadialDensity
    fun_prop
  rw [harrisBallRadialMeasure, integrable_withDensity_iff hD.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal']
  let w (t : ℝ) := harrisBallEllipticWeight r (Real.cosh t) *
    max (harrisBallRadialDensity r t) 0
  change IntegrableOn w (Ioi (0 : ℝ))
  have hw : Continuous w := hF.mul (hD.max continuous_const)
  have htail : IntegrableOn w (Ioi (1 : ℝ)) := by
    have hint : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Ioi (1 : ℝ)) := by
      refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
        zero_lt_one).congr_fun ?_ measurableSet_Ioi
      intro t ht
      change t ^ (-2 : ℝ) = (t ^ (2 : ℕ))⁻¹
      rw [Real.rpow_neg (zero_le_one.trans ht.le), Real.rpow_two]
    refine hint.mono' hw.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 1 < t := ht
    have hsinh : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr (zero_le_one.trans ht'.le)
    have hcosh := Real.one_le_cosh t
    have hcosh_pos := Real.cosh_pos t
    have hs_le : Real.sinh t ≤ Real.cosh t := by
      rw [Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos (-t)]
    have hdensity : harrisBallRadialDensity r t ≤ Real.cosh t ^ (2 * r) := calc
      _ ≤ Real.cosh t ^ (2 * r - 1) * Real.cosh t :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsinh hs_le _) hcosh_pos.le
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * r)]
    have hDnn : 0 ≤ harrisBallRadialDensity r t := by
      unfold harrisBallRadialDensity
      positivity
    have hloge : t - Real.log 2 ≤ Real.log (Real.cosh t) := by
      have h := Real.log_le_log (div_pos (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2))
        (show Real.exp t / 2 ≤ Real.cosh t by
          rw [Real.cosh_eq]
          linarith [Real.exp_pos (-t)])
      rwa [Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp] at h
    have hlog : t ≤ 1 + Real.log (Real.cosh t) := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (harrisBallEllipticWeight_nonneg _ _) (le_max_right _ _))]
    dsimp [w, harrisBallEllipticWeight]
    rw [max_eq_right hcosh, max_eq_left hDnn]
    calc
      _ ≤ (Real.cosh t ^ (2 * r) * (1 + Real.log (Real.cosh t)) ^ 2)⁻¹ *
          Real.cosh t ^ (2 * r) := by gcongr
      _ = ((1 + Real.log (Real.cosh t)) ^ 2)⁻¹ := by
        rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hcosh_pos.ne'), mul_one]
      _ ≤ _ := inv_anti₀ (sq_pos_of_pos (zero_lt_one.trans ht'))
        (pow_le_pow_left₀ (zero_le_one.trans ht'.le) hlog 2)
  have hcompact := hw.continuousOn.integrableOn_compact (μ := volume) (K := Icc (0 : ℝ) 1)
    isCompact_Icc
  exact (hcompact.union htail).mono_set fun t ht =>
    (le_or_gt t 1).elim (fun h => Or.inl ⟨ht.le, h⟩) Or.inr

variable {r : ℕ} {I : Type*} [DecidableEq I] {d : I}

local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "M" => harrisUnitaryComponent (n := r + 1) (d := d) d
local notation "last" => Fin.last r
local notation "J" => signatureMatrix (r + 1) r

theorem cosh_harrisBallRadius_orbit (g : G) (hg : star (M g) * J * M g = J) :
    Real.cosh (harrisBallRadius (harrisUnitaryBallOrbit g)) = ‖M g last last‖ := by
  let S := ∑ k : Fin r, Complex.normSq (M g k.castSucc last)
  let c := Complex.normSq (M g last last)
  have hcol : S - c = -1 := sum_normSq_col_last hg
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hc : 0 < c := by linarith
  have hz : harrisBallNormSq (harrisUnitaryBallOrbit g).val = S / c := by
    rw [harrisUnitaryBallOrbit_val]
    simp only [harrisBallNormSq, harrisBallCoordinates_zero_apply, Complex.normSq_div,
      ← Finset.sum_div]
    rfl
  have hcosh (t : ℝ) : 1 - Real.tanh t ^ 2 = (Real.cosh t ^ 2)⁻¹ := by
    have h : Real.cosh t ^ 2 ≠ 0 := pow_ne_zero _ (Real.cosh_pos t).ne'
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, ← div_self h, ← sub_div,
      Real.cosh_sq_sub_sinh_sq, one_div]
  let t := harrisBallRadius (harrisUnitaryBallOrbit g)
  have htanh : Real.tanh t = Real.sqrt (S / c) := by
    unfold t harrisBallRadius
    rw [hz]
    have hsqrt : Real.sqrt (S / c) < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hc]
      linarith
    exact Real.tanh_artanh ⟨by linarith [Real.sqrt_nonneg (S / c)], hsqrt⟩
  have ht := hcosh t
  rw [htanh, Real.sq_sqrt (div_nonneg hS hc.le), ← div_self hc.ne', ← sub_div,
    show c - S = 1 by linarith, one_div] at ht
  have ht' := inv_injective ht
  change Complex.normSq (M g last last) = _ at ht'
  rw [Complex.normSq_eq_norm_sq] at ht'
  exact (sq_eq_sq₀ (Real.cosh_pos t).le (norm_nonneg _)).mp ht'.symm

variable [MeasurableSpace (HarrisUnitaryGroup (r + 1) I d)]
  [BorelSpace (HarrisUnitaryGroup (r + 1) I d)]
  [MeasurableMul₂ (HarrisUnitaryGroup (r + 1) I d)]
  [MeasurableInv (HarrisUnitaryGroup (r + 1) I d)]

/-- The weight of the last diagonal entry is integrable for two-sided Haar measure. -/
theorem integrable_harrisBallEllipticWeight_last {μ : Measure G} [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] [μ.IsInvInvariant] [SFinite μ] (hr : 0 < r)
    (hM : ∀ g : G, star (M g) * J * M g = J) :
    Integrable (fun g : G => harrisBallEllipticWeight r ‖M g last last‖) μ := by
  have hm := continuous_harrisUnitaryComponent (n := r + 1) (d := d) d
  have hF : Continuous fun t => ENNReal.ofReal (harrisBallEllipticWeight r (Real.cosh t)) :=
    ENNReal.continuous_ofReal.comp ((continuous_harrisBallEllipticWeight r).comp Real.continuous_cosh)
  have hartanh : Measurable Real.artanh := by
    unfold Real.artanh
    fun_prop
  have hψ : Measurable (fun z : Fin r → ℂ =>
      ENNReal.ofReal (harrisBallEllipticWeight r
        (Real.cosh (Real.artanh (Real.sqrt (harrisBallNormSq z)))))) := by
    exact hF.measurable.comp (hartanh.comp
      (Real.continuous_sqrt.measurable.comp continuous_harrisBallNormSq.measurable))
  let ψ := fun z : Fin r → ℂ => ENNReal.ofReal (harrisBallEllipticWeight r
    (Real.cosh (Real.artanh (Real.sqrt (harrisBallNormSq z)))))
  have ht (z : Fin r → ℂ) (hz : z ∈ harrisNegativeBallSet r) :
      ∃ g : G, harrisBallCoordinates (M g, 0) = z := by
    obtain ⟨g, hg⟩ := surjective_harrisUnitaryBallOrbit (d := d) ⟨z, hz⟩
    exact ⟨g, congrArg Subtype.val hg⟩
  refine ⟨((continuous_harrisBallEllipticWeight r).comp
    (hm.matrix_elem last last).norm).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun _ => harrisBallEllipticWeight_nonneg _ _)]
  calc
    _ = ∫⁻ g, ψ (harrisBallCoordinates (M g⁻¹, 0)) ∂μ := by
      rw [show (∫⁻ g, ψ (harrisBallCoordinates (M g⁻¹, 0)) ∂μ) =
        ∫⁻ g, ψ (harrisBallCoordinates (M g, 0)) ∂μ from
          lintegral_inv_eq_self (μ := μ) fun g => ψ (harrisBallCoordinates (M g, 0))]
      refine lintegral_congr fun g => ?_
      rw [← cosh_harrisBallRadius_orbit g (hM g)]
      rfl
    _ = ballOrbitConstant μ M * ∫⁻ z, ψ z ∂ballMeasure r :=
      lintegral_ballOrbit_inv_eq μ M hM (fun i j => (hm.matrix_elem i j).measurable) ht hψ
    _ < ⊤ := by
      refine ENNReal.mul_lt_top
        (ballOrbitConstant_lt_top μ M isCompact_preimage_harrisUnitaryBallQuarter) ?_
      rw [← measurePreserving_ballSubtype_val.lintegral_comp hψ]
      obtain ⟨a, -, ha, hrad⟩ := exists_harrisBallRadius_lintegral hr
      change (∫⁻ z, ENNReal.ofReal (harrisBallEllipticWeight r
        (Real.cosh (harrisBallRadius z))) ∂ballMeasureOnSubtype r) < ⊤
      rw [hrad _ hF.measurable, ← lintegral_harrisBallRadialMeasure _ hF.measurable]
      exact ENNReal.mul_lt_top ha ((hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun _ => harrisBallEllipticWeight_nonneg _ _)).mp
          (integrable_radial_elliptic_weight hr).hasFiniteIntegral)

end Langlands.Shimura
