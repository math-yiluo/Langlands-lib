import Langlands.Representation.RealReductive.ConeBarrier
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Polynomial growth from chamber monotonicity and a spherical mean bound -/

noncomputable section

open Filter MeasureTheory Metric Set

set_option autoImplicit false

namespace Langlands.RealReductive.ConeBarrier

private theorem exists_exp_error_lt {c B : ℝ} (hc : 0 < c) (hB : 0 < B) :
    ∃ L : ℝ, ∀ t ≥ L, Real.exp (B * Real.exp (-(c * t))) < 1 + ((1 + t) ^ 2)⁻¹ := by
  have hc3 : 0 < c ^ 3 := pow_pos hc _
  let L := 1 + 48 * B / c ^ 3
  refine ⟨L, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := (le_add_of_nonneg_right (by positivity : 0 ≤ 48 * B / c ^ 3)).trans ht
  have htpos : 0 < t := by linarith
  have hlarge : 48 * B < c ^ 3 * t := by
    have h := (div_le_iff₀ hc3).mp (show 48 * B / c ^ 3 ≤ t - 1 by dsimp [L] at ht; linarith)
    nlinarith only [h, hc3]
  have hsq : (1 + t) ^ 2 ≤ 4 * t ^ 2 := by
    rw [show 4 * t ^ 2 = (2 * t) ^ 2 by ring]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mpr (by linarith)
  have hgrowth : 2 * B * (1 + t) ^ 2 < Real.exp (c * t) := calc
    _ ≤ 2 * B * (4 * t ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ < (c * t) ^ 3 / 6 := by
      have h := mul_lt_mul_of_pos_right hlarge (pow_pos htpos 2)
      nlinarith only [h]
    _ ≤ _ := by
      simpa only [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num] using
        Real.pow_div_factorial_le_exp (c * t) (mul_nonneg hc.le htpos.le) 3
  let e := B * Real.exp (-(c * t))
  have he : 0 ≤ e := mul_nonneg hB.le (Real.exp_nonneg _)
  have hsmall : 2 * e < ((1 + t) ^ 2)⁻¹ := by
    dsimp only [e]
    rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, inv_eq_one_div,
      div_lt_div_iff₀ (Real.exp_pos _) (by positivity : 0 < (1 + t) ^ 2), one_mul]
    exact hgrowth
  have hinv : ((1 + t) ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by nlinarith only [ht1, sq_nonneg t])
  have he1 : |e| ≤ 1 := by rw [abs_of_nonneg he]; linarith
  have habs := (le_abs_self (Real.exp e - 1)).trans (Real.abs_exp_sub_one_le he1)
  rw [abs_of_nonneg he] at habs
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  {μ : Measure K} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

set_option maxHeartbeats 1000000 in
theorem exists_polynomial_bound_of_mean {n : ℕ} (α : Fin n → E →L[ℝ] ℝ)
    (z : E) (hz : z ≠ 0) (hpos : ∀ i, 0 < α i z)
    (u : K → E) (hu : Continuous u) (k₀ : K) (hk₀ : u k₀ = z)
    (w : K → ℝ) (hw : Continuous w) (hwp : ∀ k, 0 < w k) (hw₁ : ∫ k, w k ∂μ = 1)
    (f : E → ℝ) (hf : Continuous f) (hfp : ∀ X, 0 < f X)
    (hmono : ∀ H X, (∀ i, α i H ≤ α i X) → f H ≤ f X)
    {B s₀ : ℝ} (hB : 0 < B)
    (hmean : ∀ (X : E) (s : ℝ), s₀ ≤ s → (∀ i, s ≤ α i X) →
      (∫ k, w k * ((f (X + u k) + f (X + -u k)) / 2) ∂μ) ≤
        Real.exp (B * Real.exp (-s)) * f X) :
    ∃ (C : ℝ) (degree : ℕ), 0 < C ∧ ∀ H : E, f H ≤ C * (1 + ‖H‖) ^ degree := by
  classical
  let S := insert 1 (Finset.univ.image fun i => α i z / 2)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  let c := S.min' hS
  have hc : 0 < c := by
    apply (Finset.lt_min'_iff _ _).mpr
    intro r hr
    rcases Finset.mem_insert.mp hr with hr | hr
    · rw [hr]; norm_num
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      exact div_pos (hpos i) (by norm_num)
  have hcα (i : Fin n) : 2 * c ≤ α i z := by
    have hm := S.min'_le (α i z / 2) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    change c ≤ α i z / 2 at hm
    linarith
  let D := 1 + ∑ i, ‖α i‖ / c
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => div_nonneg (norm_nonneg (α i)) hc.le)
  have hDα (i : Fin n) : ‖α i‖ ≤ c * D := by
    have hs := Finset.single_le_sum (f := fun i => ‖α i‖ / c)
      (fun j _ => div_nonneg (norm_nonneg (α j)) hc.le) (Finset.mem_univ i)
    have h : ‖α i‖ / c ≤ D := by dsimp [D]; linarith
    simpa only [mul_comm D c] using (div_le_iff₀ hc).mp h
  let t : E →L[ℝ] ℝ := (‖z‖ ^ 2)⁻¹ • innerSL ℝ z
  have ht : t z = 1 := by
    simp only [t, smul_apply, smul_eq_mul, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))]
  let y : E →L[ℝ] E := D • (ContinuousLinearMap.id ℝ E - t.smulRight z)
  have hy : y z = 0 := by
    simp [y, ht]
  have hdecomp (X : E) : t X • z + D⁻¹ • y X = X := by
    simp only [y, smul_apply, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, ← mul_smul,
      inv_mul_cancel₀ hD.ne', one_smul]
    abel
  have hnorm (X : E) (htX : 0 ≤ t X) (hyX : ‖y X‖ ≤ t X) :
      ‖X‖ ≤ (‖z‖ + D⁻¹) * t X := by
    calc
      ‖X‖ = ‖t X • z + D⁻¹ • y X‖ := by rw [hdecomp X]
      _ ≤ ‖t X • z‖ + ‖D⁻¹ • y X‖ := norm_add_le _ _
      _ ≤ t X * ‖z‖ + D⁻¹ * t X := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg htX,
          Real.norm_of_nonneg (inv_nonneg.mpr hD.le)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hyX (inv_nonneg.mpr hD.le))
      _ = _ := by ring
  have hroots (X : E) (htX : 0 ≤ t X) (hyX : ‖y X‖ ≤ t X) (i : Fin n) :
      c * t X ≤ α i X := by
    have hde := congrArg (α i) (hdecomp X)
    simp only [map_add, map_smul, smul_eq_mul] at hde
    have hlow : -(‖α i‖ * ‖y X‖) ≤ α i (y X) :=
      (neg_le_neg ((α i).le_opNorm (y X))).trans (neg_abs_le _)
    have herr : D⁻¹ * (‖α i‖ * ‖y X‖) ≤ c * t X := calc
      _ = (D⁻¹ * ‖α i‖) * ‖y X‖ := by ring
      _ ≤ c * t X := mul_le_mul (by
        rw [← div_eq_inv_mul, div_le_iff₀ hD]
        exact hDα i) hyX (norm_nonneg _) hc.le
    have hmul := mul_le_mul_of_nonneg_left (hcα i) htX
    have hlow' := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hD.le)
    linarith only [hde, herr, hmul, hlow']
  let U : Set K := {k | 1 / 2 < t (u k) ∧ ‖y (u k)‖ < 1 / 2 / 2}
  have hU : IsOpen U := (isOpen_lt continuous_const (t.continuous.comp hu)).inter
    (isOpen_lt (y.continuous.comp hu).norm continuous_const)
  have hU₀ : U.Nonempty := ⟨k₀, by simp only [U, mem_ofPred_eq, hk₀, ht, hy, norm_zero]; norm_num⟩
  have hwint := hw.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hmass : 0 < ∫ k in U, w k ∂μ := by
    have hwSupp : Function.support w = univ := by ext k; simp [(hwp k).ne']
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun k => (hwp k).le) hwint.integrableOn,
      hwSupp, univ_inter]
    exact hU.measure_pos μ hU₀
  obtain ⟨M, hM⟩ := (isCompact_range ((y.continuous.comp hu).norm.pow 2)).bddAbove
  obtain ⟨m, hm⟩ := exists_barrier_submean t y hU.measurableSet u hu w hw
    (fun k => (hwp k).le) hw₁ hmass (show 0 < max 1 M from zero_lt_one.trans_le (le_max_left _ _))
    (by norm_num : (0 : ℝ) < 1 / 2)
    (fun k => (hM (mem_range_self k)).trans (le_max_right _ _))
    (fun k (hk : k ∈ U) => ⟨hk.1.le, hk.2.le⟩)
  obtain ⟨J, hJ⟩ := (isCompact_range (t.continuous.comp hu).abs).bddAbove
  let P := max 1 J
  have hP : 0 ≤ P := zero_le_one.trans (le_max_left _ _)
  have hstep (k : K) : |t (u k)| ≤ P := (hJ (mem_range_self k)).trans (le_max_right _ _)
  obtain ⟨L₀, hL₀⟩ := exists_exp_error_lt hc hB
  let L := max 0 (max L₀ (s₀ / c))
  have hL : 0 ≤ L := le_max_left _ _
  have hLerr : L₀ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hLs : s₀ ≤ c * L := by
    rw [mul_comm, ← div_le_iff₀ hc]
    exact (le_max_right _ _).trans (le_max_right _ _)
  let b := barrier t y L m
  have hb : Continuous b := continuous_barrier t y L m
  let X₀ := (L + 1) • z
  have ht₀ : t X₀ = L + 1 := by simp [X₀, ht]
  have hy₀ : y X₀ = 0 := by simp [X₀, hy]
  have hb₀ : b X₀ = 1 := by simp [b, barrier, quadratic, ht₀, hy₀]
  let C₀ := L + 1 + P + D
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; linarith
  let p := (m + 2) * 2
  refine ⟨f X₀ * C₀ ^ p, p, mul_pos (hfp X₀) (pow_pos hC₀ _), fun H => ?_⟩
  let T := L + 1 + D * ‖H‖
  let cap := T + P
  let Q : Set E := {X | L ≤ t X ∧ t X ≤ cap ∧ ‖y X‖ ≤ t X - L}
  have hQ : IsClosed Q := (isClosed_le continuous_const t.continuous).inter
    ((isClosed_le t.continuous continuous_const).inter
      (isClosed_le y.continuous.norm (t.continuous.sub continuous_const)))
  have hQ₀ : X₀ ∈ Q := by
    simp only [Q, mem_ofPred_eq, ht₀, hy₀, norm_zero]
    have hDn : 0 ≤ D * ‖H‖ := by positivity
    dsimp only [T, cap]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hQc : IsCompact Q :=
    (isCompact_closedBall (0 : E) ((‖z‖ + D⁻¹) * cap)).of_isClosed_subset hQ (fun X hX => by
      rw [mem_closedBall, dist_zero_right]
      have htX : 0 ≤ t X := hL.trans hX.1
      have hyX : ‖y X‖ ≤ t X := hX.2.2.trans (sub_le_self _ hL)
      exact (hnorm X htX hyX).trans (mul_le_mul_of_nonneg_left hX.2.1 (by positivity)))
  obtain ⟨X, hX, hmax⟩ := hQc.exists_isMaxOn ⟨X₀, hQ₀⟩
    (hb.div hf (fun Y => (hfp Y).ne')).continuousOn
  have hmax' := isMaxOn_iff.mp hmax
  change ∀ Y ∈ Q, b Y / f Y ≤ b X / f X at hmax'
  have hratio : 1 / f X₀ ≤ b X / f X := by simpa only [hb₀] using hmax' X₀ hQ₀
  have hratio_pos : 0 < b X / f X := (one_div_pos.mpr (hfp X₀)).trans_le hratio
  have hbX : 0 < b X := by simpa only [zero_mul] using (lt_div_iff₀ (hfp X)).mp hratio_pos
  have hqX : 0 < quadratic t y L X := (barrier_pos_iff t y L m X).mp hbX
  have htx : L < t X := sub_pos.mp (axial_pos_of_quadratic_pos hqX)
  have htX : 0 ≤ t X := hL.trans htx.le
  have hyX : ‖y X‖ ≤ t X := hX.2.2.trans (sub_le_self _ hL)
  have hfar : T ≤ t X := by
    by_contra! hnear
    let A := b X / f X
    have hA : 0 < A := hratio_pos
    have hdom (Y : E) (hY : t Y ≤ cap) : b Y ≤ A * f Y := by
      by_cases hp : 0 < b Y
      · have hq := (barrier_pos_iff t y L m Y).mp hp
        have hY' : Y ∈ Q :=
          ⟨(sub_pos.mp (axial_pos_of_quadratic_pos hq)).le, hY,
            (transverse_lt_of_quadratic_pos hq).le⟩
        exact (div_le_iff₀ (hfp Y)).mp (hmax' Y hY')
      · exact (le_of_not_gt hp).trans (mul_nonneg hA.le (hfp Y).le)
    let mf (g : E → ℝ) (k : K) := w k * ((g (X + u k) + g (X + -u k)) / 2)
    have hint (g : E → ℝ) (hg : Continuous g) : Integrable (mf g) μ :=
      (hw.mul (((hg.comp (continuous_const.add hu)).add
        (hg.comp (continuous_const.add hu.neg))).div_const _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcomp : (∫ k, mf b k ∂μ) ≤ A * ∫ k, mf f k ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono (hint b hb) ((hint f hf).const_mul _) fun k => ?_
      have h₁ : t (X + u k) ≤ cap := by
        rw [map_add]
        dsimp only [cap]
        linarith only [hnear, (le_abs_self (t (u k))).trans (hstep k)]
      have h₂ : t (X + -u k) ≤ cap := by
        rw [map_add, map_neg]
        dsimp only [cap]
        linarith only [hnear, (neg_le_abs (t (u k))).trans (hstep k)]
      have h := add_le_add (hdom _ h₁) (hdom _ h₂)
      simp only [mf]
      calc
        _ ≤ w k * (A * ((f (X + u k) + f (X + -u k)) / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (hwp k).le
          linarith only [h]
        _ = _ := by ring
    have hsuper := hmean X (c * t X)
      (hLs.trans (mul_le_mul_of_nonneg_left htx.le hc.le)) (hroots X htX hyX)
    have herror := hL₀ (t X) (hLerr.trans htx.le)
    have hsub := hm hL hqX
    change _ ≤ ∫ k, mf b k ∂μ at hsub
    change (∫ k, mf f k ∂μ) ≤ _ at hsuper
    have hAeq : A * f X = b X := div_mul_cancel₀ _ (hfp X).ne'
    have hcontr := hsub.trans (hcomp.trans (mul_le_mul_of_nonneg_left hsuper hA.le))
    rw [mul_left_comm A, hAeq] at hcontr
    exact (not_lt_of_ge hcontr) (mul_lt_mul_of_pos_right herror hbX)
  have hcmp : f H ≤ f X := by
    apply hmono
    intro i
    calc
      α i H ≤ ‖α i‖ * ‖H‖ := (le_abs_self _).trans ((α i).le_opNorm H)
      _ ≤ (c * D) * ‖H‖ := mul_le_mul_of_nonneg_right (hDα i) (norm_nonneg _)
      _ ≤ c * t X := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hc.le
        dsimp only [T] at hfar
        linarith
      _ ≤ _ := hroots X htX hyX i
  have hxbound : f X ≤ f X₀ * b X := by
    simpa only [one_mul, mul_comm (b X)] using (div_le_div_iff₀ (hfp X₀) (hfp X)).mp hratio
  have hcap : cap ≤ C₀ * (1 + ‖H‖) := by
    dsimp only [cap, T, C₀]
    have hnon := mul_nonneg (show 0 ≤ L + 1 + P by linarith) (norm_nonneg H)
    nlinarith only [hnon, hD]
  have hbcap : b X ≤ (C₀ * (1 + ‖H‖)) ^ p := by
    have hqval : quadratic t y L X ≤ (C₀ * (1 + ‖H‖)) ^ 2 := calc
      _ ≤ (t X - L) ^ 2 := by
        rw [quadratic, max_eq_left (sub_nonneg.mpr hX.1)]
        exact sub_le_self _ (sq_nonneg _)
      _ ≤ _ := (sq_le_sq₀ (sub_nonneg.mpr hX.1) (by positivity)).mpr
        ((sub_le_self _ hL).trans (hX.2.1.trans hcap))
    dsimp only [b, barrier]
    rw [show p = 2 * (m + 2) by dsimp only [p]; omega, pow_mul, max_eq_left hqX.le]
    exact pow_le_pow_left₀ hqX.le hqval _
  calc
    f H ≤ f X₀ * b X := hcmp.trans hxbound
    _ ≤ f X₀ * (C₀ * (1 + ‖H‖)) ^ p := mul_le_mul_of_nonneg_left hbcap (hfp X₀).le
    _ = _ := by rw [mul_pow, mul_assoc]

end Langlands.RealReductive.ConeBarrier
