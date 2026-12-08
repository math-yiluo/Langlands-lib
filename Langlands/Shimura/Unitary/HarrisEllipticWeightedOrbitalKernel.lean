import Langlands.Analysis.ComplexAffinePowerIntegral
import Batteries.Tactic.OpenPrivate

/-! # The weighted elliptic orbital kernel in Harris ball coordinates -/

noncomputable section

open Langlands.Analysis MeasureTheory Set
open scoped BigOperators ENNReal

set_option autoImplicit false

namespace Langlands.Shimura

open private lintegral_Ioi_affine_rpow ae_pos_orthant
  from Langlands.Analysis.AffineOrthantPowerIntegral

local notation "ray" => volume.restrict (Ioi (0 : ℝ))

private theorem lintegral_oblique_halfLine_bound {a b d c g s : ℝ}
    (ha : 0 < a) (hd : 0 ≤ d) (hg : 0 < g) (hs : 1 < s) (hgap : g ≤ d + |c|) :
    (∫⁻ t : ℝ in Ioi 0,
      ENNReal.ofReal (‖((a + d * t : ℝ) : ℂ) + ((b + c * t : ℝ) : ℂ) * Complex.I‖ ^ (-s))) ≤
      ENNReal.ofReal ((4 * (2 : ℝ) ^ s / (s - 1)) * a ^ (1 - s) / g) := by
  have hspos : 0 < s - 1 := sub_pos.mpr hs
  have hpow : 0 ≤ a ^ (1 - s) := Real.rpow_nonneg ha.le _
  by_cases h : g / 2 ≤ |c|
  · have hc : 0 < |c| := (half_pos hg).trans_le h
    refine (complexAffinePowerIntegralBound_Ioi ha (abs_pos.mp hc) hd hs).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hratio : 1 / |c| ≤ 2 / g := (div_le_div_iff₀ hc hg).mpr (by linarith)
    calc
      _ = (2 ^ s * (2 * a ^ (1 - s) / (s - 1))) * (1 / |c|) := by ring
      _ ≤ (2 ^ s * (2 * a ^ (1 - s) / (s - 1))) * (2 / g) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = _ := by ring
  · have hd' : g / 2 ≤ d := by linarith [lt_of_not_ge h]
    have hdpos : 0 < d := (half_pos hg).trans_le hd'
    have hmajorant : (∫⁻ t : ℝ in Ioi 0,
        ENNReal.ofReal (‖((a + d * t : ℝ) : ℂ) + ((b + c * t : ℝ) : ℂ) * Complex.I‖ ^ (-s))) ≤
        ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal ((a + d * t) ^ (-s)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have hat : 0 < a + d * t := add_pos_of_pos_of_nonneg ha (mul_nonneg hd ht.le)
      have hre : a + d * t ≤ ‖((a + d * t : ℝ) : ℂ) + ((b + c * t : ℝ) : ℂ) * Complex.I‖ := by
        simpa [abs_of_pos hat, Complex.mul_re] using
          Complex.abs_re_le_norm (((a + d * t : ℝ) : ℂ) + ((b + c * t : ℝ) : ℂ) * Complex.I)
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hat hre (by linarith))
    rw [lintegral_Ioi_affine_rpow ha hdpos hs] at hmajorant
    refine hmajorant.trans (ENNReal.ofReal_le_ofReal ?_)
    have hratio : 1 / d ≤ 2 / g := (div_le_div_iff₀ hdpos hg).mpr (by linarith)
    have htwo : 1 ≤ (2 : ℝ) ^ s := Real.one_le_rpow (by norm_num) (by linarith)
    calc
      _ = (a ^ (1 - s) / (s - 1)) * (1 / d) := by
        simp only [div_eq_mul_inv, mul_inv]
        ring
      _ ≤ (a ^ (1 - s) / (s - 1)) * (2 / g) :=
        mul_le_mul_of_nonneg_left hratio (div_nonneg hpow hspos.le)
      _ = (2 / (s - 1)) * a ^ (1 - s) / g := by ring
      _ ≤ _ := by
        gcongr
        linarith

private def compactPhasePairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- The product of all pairwise gaps between compact phase coordinates. -/
def harrisCompactPhaseGapProduct {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  ∏ p ∈ compactPhasePairs n, ‖z p.1 - z p.2‖

private theorem compactPhaseGapProduct_le {n : ℕ} (z : Fin (n + 1) → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (k : Fin (n + 1)) (hk : z k ≠ 1)
    (hmin : ∀ i, ‖1 - z k‖ ≤ ‖1 - z i‖) :
    harrisCompactPhaseGapProduct z ≤
      ((2 : ℝ) ^ ((n + 1) * (n + 1)) * (2 : ℝ) ^ n) * ∏ j : Fin n, ‖1 - z (k.succAbove j)‖ := by
  classical
  let d (i : Fin (n + 1)) := ‖1 - z i‖
  let g (p : Fin (n + 1) × Fin (n + 1)) := ‖z p.1 - z p.2‖
  let T := compactPhasePairs (n + 1)
  let S := (Finset.univ : Finset (Fin (n + 1))).erase k
  let p (i : Fin (n + 1)) := (min k i, max k i)
  have hpval (i : Fin (n + 1)) : (p i).1.val + (p i).2.val = k.val + i.val := by
    rcases le_total k i with h | h
    · simp [p, min_eq_left h, max_eq_right h]
    · simp [p, min_eq_right h, max_eq_left h, Nat.add_comm]
  have hinj : Function.Injective p := by
    intro i j h
    have he := congrArg (fun q : Fin (n + 1) × Fin (n + 1) => q.1.val + q.2.val) h
    rw [hpval, hpval] at he
    exact Fin.ext (Nat.add_left_cancel he)
  have hsub : S.image p ⊆ T := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases lt_or_gt_of_ne hik with h | h
    · simpa only [p, min_eq_right h.le, max_eq_left h.le] using h
    · simpa only [p, min_eq_left h.le, max_eq_right h.le] using h
  have hgap (i : Fin (n + 1)) : g (p i) ≤ 2 * d i := by
    have hle : ‖z k - z i‖ ≤ 2 * d i := by
      have h := norm_sub_le (1 - z i) (1 - z k)
      rw [show (1 - z i) - (1 - z k) = z k - z i by ring] at h
      exact h.trans (by dsimp only [d]; linarith [hmin i])
    rcases le_total k i with h | h
    · simpa only [p, g, min_eq_left h, max_eq_right h] using hle
    · simpa only [p, g, min_eq_right h, max_eq_left h, norm_sub_rev (z i) (z k)] using hle
  have hS : ∏ i ∈ S, d i = ∏ j : Fin n, d (k.succAbove j) := by
    have hdk : d k ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hk.symm)
    apply mul_left_cancel₀ hdk
    change d k * ∏ i ∈ Finset.univ.erase k, d i = _
    rw [Finset.mul_prod_erase Finset.univ d (Finset.mem_univ k), ← k.prod_univ_succAbove]
  have hselected : ∏ q ∈ S.image p, g q ≤ (2 : ℝ) ^ n * ∏ j : Fin n, d (k.succAbove j) := by
    rw [Finset.prod_image (fun _ _ _ _ h => hinj h)]
    calc
      _ ≤ ∏ i ∈ S, (2 * d i) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hgap i)
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hS]
        simp [S]
  have hrest : ∏ q ∈ T \ S.image p, g q ≤ (2 : ℝ) ^ ((n + 1) * (n + 1)) := by
    have hcard : (T \ S.image p).card ≤ (n + 1) * (n + 1) := by
      simpa only [Fintype.card_prod, Fintype.card_fin] using Finset.card_le_univ (T \ S.image p)
    calc
      _ ≤ ∏ q ∈ T \ S.image p, (2 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (by
        intro q _
        exact (norm_sub_le _ _).trans_eq (by rw [hz, hz]; norm_num))
      _ ≤ _ := by rw [Finset.prod_const]; exact pow_le_pow_right₀ (by norm_num) hcard
  change ∏ q ∈ T, g q ≤ _
  rw [← Finset.prod_sdiff hsub]
  exact (mul_le_mul hrest hselected (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans_eq
    (by dsimp only [d]; ring)

private theorem phaseGap_sq {z : ℂ} (hz : ‖z‖ = 1) : ‖1 - z‖ ^ 2 = 2 * (1 - z.re) := by
  have h := congrArg (· ^ 2) hz
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  nlinarith

/-- In the elliptic ball model the last matrix entry, divided by the unit phase
of the negative line, is `1 + ∑ (1 - z i) * x i`. The weight is the product
of the positive-to-negative gaps and the gaps among positive eigenvalues. -/
def harrisEllipticWeightedOrbitalKernel {n : ℕ} (z : Fin (n + 1) → ℂ) (η : ℝ) : ℝ≥0∞ :=
  let s := (n : ℝ) + 1 + η
  ENNReal.ofReal ((∏ i, ‖1 - z i‖) * harrisCompactPhaseGapProduct z) *
    (∫⁻ x : Fin (n + 1) → ℝ, ENNReal.ofReal (‖1 + ∑ i, (1 - z i) * (x i : ℂ)‖ ^ (-s))
      ∂positiveOrthantMeasure (n + 1))

/-- The gap-weighted elliptic model is bounded uniformly in the compact phase
coordinates when the inverse power exponent exceeds the noncompact rank threshold. -/
def HarrisEllipticWeightedOrbitalKernelStatement : Prop :=
  ∀ (n : ℕ) (η : ℝ), 0 < η →
    ∃ K : ℝ, 0 < K ∧ ∀ z : Fin (n + 1) → ℂ, (∀ i, ‖z i‖ = 1) →
      (∀ i, z i ≠ 1) → harrisEllipticWeightedOrbitalKernel z η ≤ ENNReal.ofReal K

theorem harrisEllipticWeightedOrbitalKernel_bound : HarrisEllipticWeightedOrbitalKernelStatement := by
  intro n η hη
  let s : ℝ := (n : ℝ) + 1 + η
  let C := 4 * (2 : ℝ) ^ s / (s - 1)
  let D := ∏ i : Fin n, (s - 1 - ((i.val : ℝ) + 1))
  let J := (2 : ℝ) ^ ((n + 1) * (n + 1)) * (2 : ℝ) ^ n
  let K := J * C * (2 : ℝ) ^ n / D
  have hs₀ : (n : ℝ) < s - 1 := by dsimp [s]; linarith
  have hs : 1 < s := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hD : 0 < D := by
    apply Finset.prod_pos
    intro i _
    have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    linarith
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨K, by dsimp [K, J]; positivity, fun z hz hz₁ => ?_⟩
  let d (i : Fin (n + 1)) := ‖1 - z i‖
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  have hmin (i : Fin (n + 1)) : d k ≤ d i := hk i (Finset.mem_univ _)
  have hd (i : Fin (n + 1)) : 0 < d i := norm_pos_iff.mpr (sub_ne_zero.mpr (hz₁ i).symm)
  let u := (1 - z k).re
  let v := (1 - z k).im
  have hu : 0 ≤ u := sub_nonneg.mpr (by
    have h := Complex.abs_re_le_norm (z k)
    rw [hz] at h
    exact (abs_le.mp h).2)
  have hgap : d k ≤ u + |v| := by
    simpa only [d, u, v, abs_of_nonneg hu] using Complex.norm_le_abs_re_add_abs_im (1 - z k)
  let b (i : Fin n) : ℝ := (1 - z (k.succAbove i)).re
  let A (x : Fin n → ℝ) : ℝ := 1 + ∑ i, b i * x i
  let B (x : Fin n → ℝ) : ℝ := ∑ i, (1 - z (k.succAbove i)).im * x i
  have hb (i : Fin n) : b i = (d (k.succAbove i)) ^ 2 / 2 := by
    have h := phaseGap_sq (hz (k.succAbove i))
    dsimp [b, d]
    linarith
  have hbpos (i : Fin n) : 0 < b i := by
    rw [hb]
    exact div_pos (pow_pos (hd (k.succAbove i)) _) (by norm_num)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k
  have he : MeasurePreserving e (positiveOrthantMeasure (n + 1))
      ((ray).prod (positiveOrthantMeasure n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ray) k
  let f (x : Fin (n + 1) → ℝ) := ENNReal.ofReal (‖1 + ∑ i, (1 - z i) * (x i : ℂ)‖ ^ (-s))
  have hf : Measurable f := by unfold f; fun_prop
  have hsplit (t : ℝ) (x : Fin n → ℝ) :
      f (e.symm (t, x)) =
        ENNReal.ofReal (‖((A x + u * t : ℝ) : ℂ) + ((B x + v * t : ℝ) : ℂ) * Complex.I‖ ^ (-s)) := by
    dsimp only [f, e]
    rw [k.sum_univ_succAbove]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    apply congrArg (fun w : ℂ => ENNReal.ofReal (‖w‖ ^ (-s)))
    apply Complex.ext
    · have hsum : (∑ i : Fin n, (1 - z (k.succAbove i)) * (x i : ℂ)).re = ∑ i, b i * x i := by
        rw [← Complex.reCLM_apply, map_sum]
        simp [b, Complex.mul_re]
      simp [A, u, Complex.mul_re, hsum]
      ring
    · have hsum : (∑ i : Fin n, (1 - z (k.succAbove i)) * (x i : ℂ)).im = B x := by
        rw [← Complex.imCLM_apply, map_sum]
        simp [B, Complex.mul_im]
      simp [v, Complex.mul_im, hsum]
      ring
  have hraw : (∫⁻ x, f x ∂positiveOrthantMeasure (n + 1)) ≤
      ENNReal.ofReal ((C / d k) / ((∏ i, b i) * D)) := by
    let : SigmaFinite (positiveOrthantMeasure n) := by unfold positiveOrthantMeasure; infer_instance
    rw [← he.symm.lintegral_comp hf,
      lintegral_prod_symm' (fun y => f (e.symm y)) (hf.comp e.symm.measurable)]
    have hcoef : 0 ≤ C / d k := div_nonneg hC.le (hd k).le
    have hinner : ∀ᵐ x ∂positiveOrthantMeasure n, (∫⁻ t : ℝ, f (e.symm (t, x)) ∂ray) ≤
        ENNReal.ofReal (C / d k) * ENNReal.ofReal (A x ^ (-(s - 1))) := by
      filter_upwards [ae_pos_orthant n] with x hx
      simp_rw [hsplit]
      have hAx : 0 < A x := add_pos_of_pos_of_nonneg zero_lt_one
        (Finset.sum_nonneg fun i _ => mul_nonneg (hbpos i).le (hx i).le)
      refine (lintegral_oblique_halfLine_bound hAx hu (hd k) hs hgap).trans_eq ?_
      rw [← ENNReal.ofReal_mul hcoef]
      congr 1
      rw [show -(s - 1) = 1 - s by ring]
      dsimp [C]
      ring
    refine (lintegral_mono_ae hinner).trans_eq ?_
    rw [lintegral_const_mul _ (by unfold A; fun_prop),
      affineOrthantPowerIntegral n b 1 (s - 1) zero_lt_one hbpos hs₀,
      ← ENNReal.ofReal_mul hcoef, Real.one_rpow]
    change ENNReal.ofReal ((C / d k) * (1 / ((∏ i, b i) * D))) = _
    rw [mul_one_div]
  let P := ∏ i : Fin n, d (k.succAbove i)
  have hP : 0 < P := Finset.prod_pos fun i _ => hd (k.succAbove i)
  have hprod : ∏ i, b i = P ^ 2 / (2 : ℝ) ^ n := by
    simp_rw [hb, Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rfl
  have hweight : (∏ i, d i) * harrisCompactPhaseGapProduct z ≤ d k * P * (J * P) := by
    rw [k.prod_univ_succAbove]
    exact mul_le_mul_of_nonneg_left (compactPhaseGapProduct_le z hz k (hz₁ k) hmin)
      (mul_nonneg (hd k).le hP.le)
  change ENNReal.ofReal ((∏ i, d i) * harrisCompactPhaseGapProduct z) *
    (∫⁻ x, f x ∂positiveOrthantMeasure (n + 1)) ≤ _
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hweight) hraw).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by dsimp only [J]; positivity), hprod]
  congr 1
  dsimp only [K]
  field_simp [(hd k).ne', hP.ne', hD.ne']

end Langlands.Shimura
