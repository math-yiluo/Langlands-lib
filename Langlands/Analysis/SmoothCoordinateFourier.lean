import Langlands.HarmonicAnalysis.TorusFourierInversion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # Uniform truncation of a smooth real-coordinate profile on a product of circles -/

noncomputable section

open MeasureTheory Filter
open scoped ContDiff ComplexConjugate

set_option autoImplicit false

namespace Langlands.Analysis

open Langlands.Plancherel Langlands.HarmonicAnalysis.TorusFourier

section Fourier

variable {J Y : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The scaled real parts of circle coordinates. -/
def cosineCoordinates (r : ℝ) (z : J → Circle) : J → ℝ :=
  fun j => r * ((z j : Circle) : ℂ).re

omit [Fintype J] [DecidableEq J] in
private theorem continuous_cosineCoordinates (r : ℝ) : Continuous (cosineCoordinates (J := J) r) :=
  continuous_pi fun j => continuous_const.mul
    (Complex.continuous_re.comp (continuous_subtype_val.comp (continuous_apply j)))

omit [DecidableEq J] in
private theorem contDiff_cosineCoordinates_exp (r : ℝ) :
    ContDiff ℝ ∞ (fun θ : J → ℝ => cosineCoordinates r (finiteTorusExp θ)) := by
  refine contDiff_pi.mpr fun j => ?_
  change ContDiff ℝ ∞ (fun θ : J → ℝ => r * (((Circle.exp (θ j) : Circle) : ℂ)).re)
  simp_rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ => ℝ) j))

omit [DecidableEq J] in
private theorem smooth_slice {H : (J → Circle) → Y → ℂ}
    (hH : ContDiff ℝ ∞ (fun p : (J → ℝ) × Y => H (finiteTorusExp p.1) p.2)) (y : Y) :
    IsSmoothFiniteTorusFunction (fun z => H z y) :=
  hH.comp (contDiff_id.prodMk contDiff_const)

private theorem smooth_torusAngle_lift {H : (J → Circle) → Y → ℂ}
    (hH : ContDiff ℝ ∞ (fun p : (J → ℝ) × Y => H (finiteTorusExp p.1) p.2)) (j : J) (k : ℕ) :
    ContDiff ℝ ∞ (fun p : (J → ℝ) × Y =>
      ((torusPartialDeriv j)^[k] (fun z => H z p.2)) (finiteTorusExp p.1)) := by
  induction k with
  | zero => exact hH
  | succ k ih =>
      let Hk (p : (J → ℝ) × Y) := ((torusPartialDeriv j)^[k] (fun z => H z p.2)) (finiteTorusExp p.1)
      let v : (J → ℝ) × Y := (Pi.single j 1, 0)
      have hD : ContDiff ℝ ∞ (fun p => (fderiv ℝ Hk p) v) :=
        (ih.fderiv_right (by simp)).clm_apply contDiff_const
      convert hD using 1
      funext p
      rw [Function.iterate_succ_apply', torusPartialDeriv_finiteTorusExp
        (isSmoothFiniteTorusFunction_iterate_torusPartialDeriv (smooth_slice hH p.2) j k)]
      let I := ContinuousLinearMap.inl ℝ (J → ℝ) Y
      have hi : HasFDerivAt (fun θ : J → ℝ => (θ, p.2)) I p.1 := by
        simpa only [I, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] using
          (I.hasFDerivAt (x := p.1)).add_const ((0 : J → ℝ), p.2)
      have hd : HasFDerivAt Hk (fderiv ℝ Hk p) p := (ih.differentiable (by simp) p).hasFDerivAt
      exact congrArg (fun D : (J → ℝ) →L[ℝ] ℂ => D (Pi.single j 1))
        (hd.comp p.1 hi).fderiv

private theorem continuous_torusAngle {H : (J → Circle) → Y → ℂ}
    (hH : ContDiff ℝ ∞ (fun p : (J → ℝ) × Y => H (finiteTorusExp p.1) p.2)) (j : J) (k : ℕ) :
    Continuous (fun p : (J → Circle) × Y => ((torusPartialDeriv j)^[k] (fun z => H z p.2)) p.1) :=
  ((isOpenQuotientMap_finiteTorusExp J).prodMap IsOpenQuotientMap.id).isQuotientMap.continuous_iff.mpr
    (smooth_torusAngle_lift hH j k).continuous

private theorem exists_uniform_angleBounds {S : Set Y} (hS : IsCompact S)
    {H : (J → Circle) → Y → ℂ} (hH : Continuous (fun p : (J → Circle) × Y => H p.1 p.2))
    (hs : ContDiff ℝ ∞ (fun p : (J → ℝ) × Y => H (finiteTorusExp p.1) p.2)) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ y ∈ S, ∀ z, ‖H z y‖ ≤ M) ∧
      ∀ y ∈ S, ∀ j z, ‖((torusPartialDeriv j)^[k] (fun w => H w y)) z‖ ≤ M := by
  let U : Set ((J → Circle) × Y) := Set.univ ×ˢ S
  have hU : IsCompact U := isCompact_univ.prod hS
  obtain ⟨M₀, hM₀⟩ := hU.exists_bound_of_continuousOn hH.continuousOn
  choose Mj hMj using fun j => hU.exists_bound_of_continuousOn (continuous_torusAngle hs j k).continuousOn
  let M := |M₀| + ∑ j, |Mj j|
  have hsM : 0 ≤ ∑ j, |Mj j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨M, add_nonneg (abs_nonneg _) hsM, ?_, ?_⟩
  · intro y hy z
    exact (hM₀ (z, y) ⟨Set.mem_univ _, hy⟩).trans ((le_abs_self _).trans
      (le_add_of_nonneg_right hsM))
  · intro y hy j z
    have hj : |Mj j| ≤ ∑ i, |Mj i| := Finset.single_le_sum (f := fun i => |Mj i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    exact (hMj j (z, y) ⟨Set.mem_univ _, hy⟩).trans ((le_abs_self _).trans
      (hj.trans (le_add_of_nonneg_left (abs_nonneg _))))

/-- The box of frequencies of absolute value at most `m` in each coordinate. -/
def coordinateFrequencyBox (m : ℕ) : Finset (J → ℤ) :=
  Fintype.piFinset (fun _ : J => Finset.Icc (-(m : ℤ)) m)

omit [DecidableEq J] in
private theorem measureProbabilityTorus_exists : ∃ ν : Measure (J → Circle),
    ν.IsHaarMeasure ∧ IsProbabilityMeasure ν := by
  let K : TopologicalSpace.PositiveCompacts (J → Circle) := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  exact ⟨Measure.haarMeasure K, Measure.isHaarMeasure_haarMeasure K, ⟨Measure.haarMeasure_self⟩⟩

private def productMajorant (a : J → ℤ) : ℝ :=
  ∏ j, ((1 + |(a j : ℝ)|) ^ 2)⁻¹

private theorem norm_ge_of_notMem_box {m : ℕ} {a : J → ℤ} (ha : a ∉ coordinateFrequencyBox m) :
    (m : ℝ) ≤ ‖a‖ := by
  by_contra! h
  apply ha
  refine Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
  have h' : |(a j : ℝ)| ≤ (m : ℝ) := (by
    simpa only [Int.norm_eq_abs] using norm_le_pi_norm a j : |(a j : ℝ)| ≤ ‖a‖).trans h.le
  exact_mod_cast abs_le.mp h'

set_option maxHeartbeats 400000 in
private theorem norm_partialSum_error (ν : Measure (J → Circle)) [ν.IsMulLeftInvariant]
    [IsProbabilityMeasure ν] {f : (J → Circle) → ℂ} (hf : IsSmoothFiniteTorusFunction f)
    (q m : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hc : ∀ a, (1 + ‖a‖) ^ (q + 2 * Fintype.card J) * ‖torusFourierCoeff ν f a‖ ≤ B)
    (z : J → Circle) :
    ‖f z - ∑ a ∈ coordinateFrequencyBox m, torusFourierCoeff ν f a * conj (torusCharacter a z)‖ ≤
      (B * ∑' a : J → ℤ, productMajorant a) / ((m : ℝ) + 1) ^ q := by
  let U (a : J → ℤ) := torusFourierCoeff ν f a * conj (torusCharacter a z)
  let T := coordinateFrequencyBox (J := J) m
  have hU (a : J → ℤ) : ‖U a‖ = ‖torusFourierCoeff ν f a‖ := by
    simp only [U, norm_mul, RCLike.norm_conj, norm_torusCharacter, mul_one]
  have hsU : Summable (fun a => ‖U a‖) := by
    simpa only [hU] using summable_norm_torusFourierCoeff ν hf
  have hinv : (∑' a, U a) = f z :=
    (hasSum_torusFourierCoeff_mul_conj_of_isProbabilityMeasure ν hf.continuous
      (summable_norm_torusFourierCoeff ν hf) z).tsum_eq
  have htail : f z - ∑ a ∈ T, U a = ∑' a : {a // a ∉ T}, U a.val := by
    rw [← hinv, ← hsU.of_norm.sum_add_tsum_subtype_compl T, add_sub_cancel_left]
  have hmaj : Summable (productMajorant (J := J)) := summable_prod_one_add_abs_sq_inv
  have hmaj₀ (a : J → ℤ) : 0 ≤ productMajorant a := Finset.prod_nonneg (fun _ _ => by positivity)
  have hpoint (a : {a // a ∉ T}) : ‖U a.val‖ ≤
      (B / ((m : ℝ) + 1) ^ q) * productMajorant a.val := by
    rw [hU]
    let w := ∏ j, (1 + |(a.val j : ℝ)|) ^ 2
    have hw : 0 < w := Finset.prod_pos fun _ _ => by positivity
    have hpositive : 0 < 1 + ‖a.val‖ := by positivity
    have hm : (m : ℝ) + 1 ≤ 1 + ‖a.val‖ := by
      linarith [norm_ge_of_notMem_box a.property]
    have hW : w ≤ (1 + ‖a.val‖) ^ (2 * Fintype.card J) := by
      calc
        w ≤ ∏ _ : J, (1 + ‖a.val‖) ^ 2 := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
          apply pow_le_pow_left₀ (by positivity) _ _
          have hj : |(a.val j : ℝ)| ≤ ‖a.val‖ := by
            simpa only [Int.norm_eq_abs] using norm_le_pi_norm a.val j
          exact add_le_add le_rfl hj
        _ = _ := by simp [pow_mul]
    have hh : ((m : ℝ) + 1) ^ q * w ≤ (1 + ‖a.val‖) ^ (q + 2 * Fintype.card J) := by
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hm _) hW hw.le (by positivity)
    calc
      ‖torusFourierCoeff ν f a.val‖ ≤ B / (1 + ‖a.val‖) ^ (q + 2 * Fintype.card J) :=
        (le_div_iff₀ (pow_pos hpositive _)).2 (by simpa only [mul_comm] using hc a.val)
      _ ≤ B / (((m : ℝ) + 1) ^ q * w) := div_le_div_of_nonneg_left hB (by positivity) hh
      _ = _ := by
        simp only [w, productMajorant, Finset.prod_inv_distrib, div_eq_mul_inv, mul_inv_rev]
        ring
  change ‖f z - ∑ a ∈ T, U a‖ ≤ _
  rw [htail]
  calc
    ‖∑' a : {a // a ∉ T}, U a.val‖ ≤ ∑' a : {a // a ∉ T}, ‖U a.val‖ :=
      norm_tsum_le_tsum_norm (hsU.subtype _)
    _ ≤ ∑' a : {a // a ∉ T}, (B / ((m : ℝ) + 1) ^ q) * productMajorant a.val :=
      (hsU.subtype _).tsum_le_tsum hpoint ((hmaj.subtype _).mul_left _)
    _ ≤ ∑' a : J → ℤ, (B / ((m : ℝ) + 1) ^ q) * productMajorant a := by
      exact Summable.tsum_subtype_le _ {a | a ∉ T}
        (fun a => mul_nonneg (by positivity) (hmaj₀ a)) (hmaj.mul_left _)
    _ = _ := by rw [tsum_mul_left]; ring

/-- A smooth real-coordinate family pulled back along the real parts of a product of
circles has uniform Fourier-box approximation at every power rate. -/
theorem exists_uniformFourierBoxApproximation (S : Set Y) (hS : IsCompact S) (r : ℝ)
    (F : (J → ℝ) × Y → ℂ) (hF : ContDiff ℝ ∞ F) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ c : Y → (J → ℤ) → ℂ,
      ∀ m y, y ∈ S → ∀ z : J → Circle,
        ‖F (cosineCoordinates r z, y) -
          ∑ a ∈ coordinateFrequencyBox m, c y a * conj (torusCharacter a z)‖ ≤
            C / ((m : ℝ) + 1) ^ q := by
  borelize (J → Circle)
  obtain ⟨ν, hν, hprob⟩ := measureProbabilityTorus_exists (J := J)
  let H (z : J → Circle) (y : Y) := F (cosineCoordinates r z, y)
  have hH : Continuous (fun p : (J → Circle) × Y => H p.1 p.2) :=
    hF.continuous.comp (((continuous_cosineCoordinates r).comp continuous_fst).prodMk continuous_snd)
  have hs : ContDiff ℝ ∞ (fun p : (J → ℝ) × Y => H (finiteTorusExp p.1) p.2) :=
    hF.comp (((contDiff_cosineCoordinates_exp r).comp contDiff_fst).prodMk contDiff_snd)
  let k := q + 2 * Fintype.card J
  obtain ⟨M, hM, hb, hd⟩ := exists_uniform_angleBounds hS hH hs k
  let B := (2 : ℝ) ^ k * (1 + Fintype.card J) * (M * ν.real Set.univ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B * (∑' a : J → ℤ, productMajorant a), ?_,
    fun y => torusFourierCoeff ν (fun z => H z y), fun m y hy z => ?_⟩
  · exact mul_nonneg hB (tsum_nonneg fun a => Finset.prod_nonneg (fun _ _ => by positivity))
  · exact norm_partialSum_error ν (smooth_slice hs y) q m B hB
      (one_add_norm_pow_mul_norm_torusFourierCoeff_le ν (smooth_slice hs y) k (hb y hy) (hd y hy)) z

end Fourier

end Langlands.Analysis
