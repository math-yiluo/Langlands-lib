import Langlands.Shimura.Unitary.HarrisBoundarySphereCap
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Inverse moments on the complex boundary sphere -/

set_option autoImplicit false
set_option quotPrecheck false

noncomputable section

namespace Langlands.Shimura

open Filter MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal Topology

variable {r : ℕ}

local notation "E" => EuclideanSpace ℂ (Fin r)
local notation "S" => sphere (0 : E) 1
local notation "μ" => harrisBoundarySphereMeasure r

instance instIsFiniteMeasureHarrisBoundarySphereMeasure : IsFiniteMeasure μ := by
  let e : (Fin r → ℂ) ≃L[ℝ] E :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r => ℂ)).symm
  change IsFiniteMeasure (Measure.map e volume).toSphere
  let : (Measure.map e volume).IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  infer_instance

/-- The extended nonnegative inverse moment of the distance of a
complex coordinate from `1` on the unit sphere. -/
def harrisBoundaryCoordinateMoment (i : Fin r) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ v : S, (ENNReal.ofReal ‖v.val i - 1‖) ^ (-s) ∂μ

private theorem inversePower_antitone {s : ℝ} (hs : 0 ≤ s) {x y : ℝ≥0∞} (h : x ≤ y) :
    y ^ (-s) ≤ x ^ (-s) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow h hs)

set_option maxHeartbeats 600000 in
/-- The inverse moment is finite for positive exponents below the
complex dimension. -/
theorem harrisBoundaryCoordinateMoment_lt_top (i : Fin r) {s : ℝ} (hs : 0 < s) (hsr : s < r) :
    harrisBoundaryCoordinateMoment i s < ⊤ := by
  let a : ℝ≥0∞ := ENNReal.ofReal (1 / 2)
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have haf : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have ha1 : a < 1 := by dsimp [a]; norm_num
  let d (n : ℕ) : ℝ := (1 / 2) ^ (n + 1)
  have hd0 (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hd1 (n : ℕ) : d n ≤ 1 / 2 := by
    change (1 / 2 : ℝ) ^ (n + 1) ≤ _
    rw [pow_succ]
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have hda (n : ℕ) : ENNReal.ofReal (d n) = a ^ (n + 1) :=
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)
  let cap (n : ℕ) := harrisBoundarySphereCap i (d n)
  let A (n : ℕ) := (cap n).indicator (fun _ => (a ^ (n + 2)) ^ (-s))
  let B : ℝ≥0∞ := a ^ (-s)
  have hAm (n : ℕ) : Measurable (A n) :=
    measurable_const.indicator (isOpen_harrisBoundarySphereCap i (d n)).measurableSet
  have hab (v : S) : (ENNReal.ofReal ‖v.val i - 1‖) ^ (-s) ≤ B + ∑' n, A n v := by
    let x := ENNReal.ofReal ‖v.val i - 1‖
    by_cases h : a ≤ x
    · exact (inversePower_antitone hs.le h).trans le_self_add
    · by_cases hx : x = 0
      · have hv (n : ℕ) : v ∈ cap n := by
          change ‖v.val i - 1‖ < d n
          have hz : ‖v.val i - 1‖ = 0 :=
            le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (norm_nonneg _)
          rw [hz]
          exact hd0 n
        have hA (n : ℕ) : 1 ≤ A n v := by
          change 1 ≤ (cap n).indicator (fun _ => (a ^ (n + 2)) ^ (-s)) v
          rw [indicator_of_mem (hv n)]
          simpa only [ENNReal.rpow_zero] using ENNReal.rpow_le_rpow_of_exponent_ge
            (x := a ^ (n + 2)) (y := 0) (pow_le_one₀ zero_le ha1.le) (neg_nonpos.mpr hs.le)
        have htop : (∑' n, A n v) = ⊤ := by
          apply top_unique
          rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero]
          exact ENNReal.tsum_le_tsum hA
        rw [htop, _root_.add_top]
        exact le_top
      · have hlim : Tendsto (fun n : ℕ => a ^ (n + 2)) atTop (𝓝 0) :=
          (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ha1).comp (tendsto_add_atTop_nat 2)
        have hex : ∃ n : ℕ, a ^ (n + 2) ≤ x := by
          obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (bot_lt_iff_ne_bot.mpr hx)).exists
          exact ⟨n, hn.le⟩
        let n := Nat.find hex
        have hlo : a ^ (n + 2) ≤ x := Nat.find_spec hex
        have hup : x < a ^ (n + 1) := by
          cases hn : n with
          | zero =>
              rw [zero_add, pow_one]
              exact lt_of_not_ge h
          | succ m =>
              have hmn : m < Nat.find hex := by rw [← show n = Nat.find hex from rfl, hn]; omega
              exact lt_of_not_ge (Nat.find_min hex hmn)
        have hv : v ∈ cap n := by
          change ‖v.val i - 1‖ < d n
          apply (ENNReal.ofReal_lt_ofReal_iff (hd0 n)).mp
          rw [hda]
          exact hup
        refine (inversePower_antitone hs.le hlo).trans ?_
        have he : A n v = (a ^ (n + 2)) ^ (-s) := indicator_of_mem hv _
        rw [← he]
        exact (ENNReal.le_tsum (f := fun m => A m v) n).trans le_add_self
  unfold harrisBoundaryCoordinateMoment
  refine (lintegral_mono hab).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const, lintegral_tsum (fun n => (hAm n).aemeasurable)]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top
    (ENNReal.rpow_ne_top_of_ne_zero ha0 haf).lt_top (measure_lt_top μ univ), ?_⟩
  obtain ⟨C, hC, hcap⟩ := measure_harrisBoundarySphereCap_le i
  let D := C * a ^ ((r : ℝ) - 2 * s)
  let q := a ^ ((r : ℝ) - s)
  have hq : q < 1 := ENNReal.rpow_lt_one ha1 (sub_pos.mpr hsr)
  have hterm (n : ℕ) : (∫⁻ v, A n v ∂μ) ≤ D * q ^ n := by
    change (∫⁻ v, (cap n).indicator (fun _ => (a ^ (n + 2)) ^ (-s)) v ∂μ) ≤ _
    rw [lintegral_indicator_const (isOpen_harrisBoundarySphereCap i (d n)).measurableSet]
    have hc : μ (cap n) ≤ C * (a ^ (n + 1)) ^ r := by
      rw [← hda]
      exact hcap (d n) (hd0 n) (hd1 n)
    calc
      _ ≤ (a ^ (n + 2)) ^ (-s) * (C * (a ^ (n + 1)) ^ r) := by gcongr
      _ = C * (a ^ ((n + 2 : ℕ) * (-s)) * a ^ (((n + 1 : ℕ) : ℝ) * r)) := by
        rw [← ENNReal.rpow_natCast_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast_mul]
        ac_rfl
      _ = D * q ^ n := by
        rw [← ENNReal.rpow_add _ _ ha0 haf]
        dsimp [D, q]
        rw [← ENNReal.rpow_mul_natCast, mul_assoc, ← ENNReal.rpow_add _ _ ha0 haf]
        congr 2
        push_cast
        ring
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hC (ENNReal.rpow_ne_top_of_ne_zero ha0 haf).lt_top)
    (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq))

/-- The boundary denominator at radius `b` is bounded in angular
mean by the fixed inverse moment and a power of `1 - b`. -/
theorem lintegral_boundaryDenominator_le (i : Fin r) {s b : ℝ} (hs : 0 < s) (hsr : s < r)
    (hb : 0 ≤ b) (hb1 : b < 1) :
    (∫⁻ v : S, (ENNReal.ofReal ‖(b : ℂ) * v.val i - 1‖) ^ (-(r : ℝ)) ∂μ) ≤
      ((ENNReal.ofReal (1 - b)) ^ (s - (r : ℝ)) * (2 : ℝ≥0∞) ^ s) *
        harrisBoundaryCoordinateMoment i s := by
  have hpos : 0 < 1 - b := sub_pos.mpr hb1
  let a := ENNReal.ofReal (1 - b)
  let F (v : S) := (ENNReal.ofReal ‖v.val i - 1‖) ^ (-s)
  have hmeas : Measurable F :=
    ENNReal.continuous_rpow_const.measurable.comp <| ENNReal.continuous_ofReal.measurable.comp <|
      ((((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).sub continuous_const).norm).measurable
  have hbound (v : S) : (ENNReal.ofReal ‖(b : ℂ) * v.val i - 1‖) ^ (-(r : ℝ)) ≤
      (a ^ (s - (r : ℝ)) * (2 : ℝ≥0∞) ^ s) * F v := by
    let z := v.val i
    let w := ENNReal.ofReal ‖(b : ℂ) * z - 1‖
    let x := ENNReal.ofReal ‖z - 1‖
    have hv : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
    have hz : ‖z‖ ≤ 1 := by
      apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
      have hsum : ∑ j, ‖(v.val : E) j‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hv, one_pow]
      have hi := Finset.single_le_sum (f := fun j : Fin r => ‖(v.val : E) j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      rw [hsum] at hi
      simpa only [one_pow] using hi
    have hgap : 1 - b ≤ ‖(b : ℂ) * z - 1‖ := by
      have hscale : ‖(b : ℂ) * z‖ ≤ b := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb]
        exact mul_le_of_le_one_right hb hz
      have h := norm_sub_norm_le (1 : ℂ) ((b : ℂ) * z)
      rw [norm_one, norm_sub_rev] at h
      exact (sub_le_sub_left hscale _).trans h
    have hdist : ‖z - 1‖ ≤ 2 * ‖(b : ℂ) * z - 1‖ := by
      have hscale : ‖(1 - (b : ℂ)) * z‖ ≤ 1 - b := by
        rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg hpos.le]
        exact mul_le_of_le_one_right hpos.le hz
      calc
        _ = ‖((b : ℂ) * z - 1) + (1 - (b : ℂ)) * z‖ := by congr 1; ring
        _ ≤ ‖(b : ℂ) * z - 1‖ + ‖(1 - (b : ℂ)) * z‖ := norm_add_le _ _
        _ ≤ ‖(b : ℂ) * z - 1‖ + ‖(b : ℂ) * z - 1‖ := by gcongr; exact hscale.trans hgap
        _ = _ := by ring
    have hwa : a ≤ w := ENNReal.ofReal_le_ofReal hgap
    have hw0 : w ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hpos) hwa).ne'
    have hwf : w ≠ ⊤ := ENNReal.ofReal_ne_top
    have h₁ : w ^ (s - (r : ℝ)) ≤ a ^ (s - (r : ℝ)) := by
      rw [show s - (r : ℝ) = -((r : ℝ) - s) from by ring]
      exact inversePower_antitone (sub_nonneg.mpr hsr.le) hwa
    have hdx : x / 2 ≤ w := by
      apply (ENNReal.div_le_iff (by norm_num) (by finiteness)).mpr
      have h := ENNReal.ofReal_le_ofReal hdist
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm] at h
      simpa only [ENNReal.ofReal_ofNat] using h
    have h₂ : w ^ (-s) ≤ (2 : ℝ≥0∞) ^ s * x ^ (-s) := by
      refine (inversePower_antitone hs.le hdx).trans_eq ?_
      have hf : (2 : ℝ≥0∞) ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs.le (by finiteness)
      have hn : (2 : ℝ≥0∞) ^ s ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by finiteness)).ne'
      rw [ENNReal.rpow_neg, ENNReal.div_rpow_of_nonneg _ _ hs.le,
        ENNReal.inv_div (Or.inl hf) (Or.inl hn), div_eq_mul_inv, ← ENNReal.rpow_neg]
    change w ^ (-(r : ℝ)) ≤ (a ^ (s - (r : ℝ)) * (2 : ℝ≥0∞) ^ s) * x ^ (-s)
    rw [show -(r : ℝ) = (s - (r : ℝ)) + (-s) from by ring, ENNReal.rpow_add _ _ hw0 hwf]
    exact (mul_le_mul' h₁ h₂).trans_eq (mul_assoc _ _ _).symm
  refine (lintegral_mono hbound).trans_eq ?_
  rw [lintegral_const_mul _ hmeas]
  rfl

end Langlands.Shimura
