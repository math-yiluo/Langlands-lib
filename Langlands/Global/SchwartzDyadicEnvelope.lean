import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Langlands.Global.RankinSelberg.EqualAnalyticDominated

/-! # Positive Schwartz envelopes by dyadic dilation -/

noncomputable section

set_option autoImplicit false

open Metric Set
open scoped ContDiff

namespace Langlands.Global.WeilSiegel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The nonnegative upper envelope of the weighted tail outside the `n`th scale. -/
def schwartzTail (f : SchwartzMap E ℂ) (n : ℕ) : ℝ :=
  ⨆ x : E, if (2 : ℝ) ^ n ≤ 1 + ‖x‖ then (1 + ‖x‖) * ‖f x‖ else 0

private theorem tail_bound (f : SchwartzMap E ℂ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : E),
      (if (2 : ℝ) ^ n ≤ 1 + ‖x‖ then (1 + ‖x‖) * ‖f x‖ else 0) ≤
        C / ((2 : ℝ) ^ n) ^ (k + 1) := by
  obtain ⟨C, hC⟩ := RankinSelbergGlobal.EqualAnalytic.SchwartzMap.exists_one_add_pow_mul_le f (k + 2)
  have hC₀ : 0 ≤ C := le_trans (by positivity) (hC 0)
  refine ⟨C, hC₀, fun n x => ?_⟩
  split
  · rename_i h
    rw [le_div_iff₀ (by positivity), mul_comm, ← mul_assoc]
    refine le_trans ?_ (hC x)
    rw [pow_succ _ (k + 1)]
    gcongr
  · positivity

theorem schwartzTail_ge (f : SchwartzMap E ℂ) (n : ℕ) (x : E) (hx : (2 : ℝ) ^ n ≤ 1 + ‖x‖) :
    (1 + ‖x‖) * ‖f x‖ ≤ schwartzTail f n := by
  obtain ⟨C, _, hC⟩ := tail_bound f 0
  unfold schwartzTail
  exact le_ciSup_of_le ⟨_, forall_mem_range.mpr (hC n)⟩ x (by simp [hx])

theorem schwartzTail_nonneg (f : SchwartzMap E ℂ) (n : ℕ) : 0 ≤ schwartzTail f n := by
  obtain ⟨C, _, hC⟩ := tail_bound f 0
  unfold schwartzTail
  exact le_ciSup_of_le ⟨_, forall_mem_range.mpr (hC n)⟩ 0 (by split <;> positivity)

theorem summable_schwartzTail (f : SchwartzMap E ℂ) (k : ℕ) :
    Summable fun n : ℕ => schwartzTail f n * ((2 : ℝ) ^ (n + 1)) ^ k := by
  obtain ⟨C, _, hC⟩ := tail_bound f k
  have h := (summable_geometric_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (by norm_num)).mul_left (C * 2 ^ k)
  apply Summable.of_nonneg_of_le _ _ h
  · exact fun n => mul_nonneg (schwartzTail_nonneg f n) (by positivity)
  · intro n
    have hb : schwartzTail f n ≤ C / ((2 : ℝ) ^ n) ^ (k + 1) := ciSup_le (hC n)
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_
    rw [pow_succ, pow_succ, mul_pow, div_pow, one_pow]
    field_simp

private def dyadicTerm (f : SchwartzMap E ℂ) (g : SchwartzMap E ℝ) (n : ℕ) (x : E) : ℝ :=
  schwartzTail f n • g (((2 : ℝ) ^ (n + 1))⁻¹ • x)

private theorem dyadicTerm_smooth (f : SchwartzMap E ℂ) (g : SchwartzMap E ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (dyadicTerm f g n) := by
  unfold dyadicTerm
  have h : ContDiff ℝ ∞ (fun x : E => ((2 : ℝ) ^ (n + 1))⁻¹ • x) := contDiff_const.smul contDiff_id
  exact contDiff_const.mul ((g.smooth ⊤).comp h)

private theorem dyadicTerm_bound (f : SchwartzMap E ℂ) (g : SchwartzMap E ℝ) (k j n : ℕ) (x : E) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (dyadicTerm f g n) x‖ ≤
      schwartzTail f n * ((2 : ℝ) ^ (n + 1)) ^ k * SchwartzMap.seminorm ℝ k j g := by
  let r := (2 : ℝ) ^ (n + 1)
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hg : ContDiff ℝ j (fun z : E => g (r⁻¹ • z)) :=
    (g.smooth j).comp (contDiff_const.smul contDiff_id)
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (fun z => schwartzTail f n • g (r⁻¹ • z)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' hg.contDiffAt,
    iteratedFDeriv_comp_const_smul _ (g.smooth j), norm_smul, norm_smul,
    Real.norm_of_nonneg (schwartzTail_nonneg f n), Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹ ^ j)]
  have h₁ : r⁻¹ ^ j ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hr)
  have he : ‖x‖ ^ k = r ^ k * ‖r⁻¹ • x‖ ^ k := by
    rw [← mul_pow, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹),
      ← mul_assoc, mul_inv_cancel₀ hr'.ne', one_mul]
  rw [he]
  have h₀ := schwartzTail_nonneg f n
  calc
    _ ≤ r ^ k * ‖r⁻¹ • x‖ ^ k * (schwartzTail f n *
        (1 * ‖iteratedFDeriv ℝ j g (r⁻¹ • x)‖)) := by gcongr
    _ = schwartzTail f n * r ^ k * (‖r⁻¹ • x‖ ^ k * ‖iteratedFDeriv ℝ j g (r⁻¹ • x)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℝ k j g _) (by positivity)

private theorem dyadicTerm_sum (f : SchwartzMap E ℂ) (g : SchwartzMap E ℝ) :
    ∃ ψ : SchwartzMap E ℝ, ∀ x, HasSum (fun n => dyadicTerm f g n x) (ψ x) := by
  let v := fun k j n : ℕ => schwartzTail f n * ((2 : ℝ) ^ (n + 1)) ^ k *
    SchwartzMap.seminorm ℝ k j g
  have hv (k j : ℕ) : Summable (v k j) := (summable_schwartzTail f k).mul_right _
  have h₀ (j n : ℕ) (x : E) : ‖iteratedFDeriv ℝ j (dyadicTerm f g n) x‖ ≤ v 0 j n := by
    simpa only [v, pow_zero, one_mul] using dyadicTerm_bound f g 0 j n x
  have hs : ContDiff ℝ ∞ (fun x => ∑' n, dyadicTerm f g n x) :=
    contDiff_tsum (dyadicTerm_smooth f g) (fun j _ => hv 0 j) (fun j n x _ => h₀ j n x)
  refine ⟨⟨_, hs, ?_⟩, fun x => ?_⟩
  · intro k j
    refine ⟨∑' n, v k j n, fun x => ?_⟩
    rw [iteratedFDeriv_tsum_apply (dyadicTerm_smooth f g) (fun l _ => hv 0 l)
      (fun l n x _ => h₀ l n x) (by exact_mod_cast le_top)]
    have ht := Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => h₀ j n x) (hv 0 j)
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ht) (by positivity)).trans ?_
    rw [← tsum_mul_left]
    exact (ht.mul_left _).tsum_le_tsum (fun n => dyadicTerm_bound f g k j n x) (hv k j)
  · have ht : Summable (fun n => dyadicTerm f g n x) := by
      refine Summable.of_norm_bounded (hv 0 0) fun n => ?_
      simpa only [norm_iteratedFDeriv_zero] using h₀ 0 n x
    exact ht.hasSum

/-- A positive Schwartz majorant with one spare power of decay for controlling tails. -/
theorem exists_schwartz_envelope [FiniteDimensional ℝ E] (f : SchwartzMap E ℂ) :
    ∃ ψ : SchwartzMap E ℝ, ∀ x, (1 + ‖x‖) * ‖f x‖ ≤ ψ x := by
  obtain ⟨g, -, hg, hs, hn, h0⟩ :=
    exists_contDiff_tsupport_subset (E := E) (s := Set.univ) (x := 0) (n := ⊤) Filter.univ_mem
  obtain ⟨δ, hd, he⟩ := Metric.mem_nhds_iff.mp
    ((hs.continuous.continuousAt (x := 0)).preimage_mem_nhds
      (Ioi_mem_nhds (show (1 / 2 : ℝ) < g 0 by rw [h0]; norm_num)))
  let p := fun z : E => 2 * g (δ • z)
  have hp : HasCompactSupport p := (hg.comp_homeomorph (Homeomorph.smulOfNeZero δ hd.ne')).comp_left
    (g := fun a => 2 * a) (by simp)
  have hps : ContDiff ℝ ∞ p := contDiff_const.mul (hs.comp (contDiff_const.smul contDiff_id))
  let b := hp.toSchwartzMap hps
  obtain ⟨ψ, hψ⟩ := dyadicTerm_sum f b
  refine ⟨ψ, fun x => ?_⟩
  obtain ⟨n, hl, hu⟩ := exists_nat_pow_near (show 1 ≤ 1 + ‖x‖ by simp) (show (1 : ℝ) < 2 by norm_num)
  have hb : ∀ i, 0 ≤ dyadicTerm f b i x := fun i =>
    mul_nonneg (schwartzTail_nonneg f i) (mul_nonneg (by norm_num) (hn (Set.mem_range_self _)).1)
  have hsingle : dyadicTerm f b n x ≤ ψ x := by
    simpa using sum_le_hasSum ({n} : Finset ℕ) (fun i _ => hb i) (hψ x)
  refine (schwartzTail_ge f n x hl).trans (le_trans ?_ hsingle)
  · unfold dyadicTerm
    rw [smul_eq_mul]
    apply le_mul_of_one_le_right (schwartzTail_nonneg f n)
    let y := ((2 : ℝ) ^ (n + 1))⁻¹ • x
    have hy : ‖y‖ < 1 := by
      unfold y
      rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ((2 : ℝ) ^ (n+1))⁻¹),
        inv_mul_lt_iff₀ (by positivity), mul_one]
      linarith
    have hv : δ • y ∈ ball (0 : E) δ := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hd.le]
      exact mul_lt_of_lt_one_right hd hy
    have h' : 1 / 2 < g (δ • y) := he hv
    change 1 ≤ 2 * g (δ • y)
    linarith

end Langlands.Global.WeilSiegel
