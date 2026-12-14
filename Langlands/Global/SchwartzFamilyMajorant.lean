import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Schwartz majorants for arbitrary families with uniform rapid decay -/

noncomputable section

set_option autoImplicit false

open Metric Set
open scoped ContDiff

namespace Langlands.Global.WeilSiegel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace RapidEnvelope

variable (C : ℕ → ℝ) (hC : ∀ k, 0 ≤ C k)

/-- Best common estimate from the polynomial bounds on a dyadic tail. -/
def weight (n : ℕ) : ℝ := ⨅ k : ℕ, C k / ((2 : ℝ) ^ n) ^ k

include hC in
theorem weight_nonneg (n : ℕ) : 0 ≤ weight C n :=
  le_ciInf fun k => div_nonneg (hC k) (by positivity)

include hC in
theorem summable_weight (k : ℕ) :
    Summable fun n : ℕ => weight C n * ((2 : ℝ) ^ (n + 1)) ^ k := by
  have h := (summable_geometric_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (by norm_num)).mul_left (C (k + 1) * 2 ^ k)
  apply Summable.of_nonneg_of_le _ _ h
  · exact fun n => mul_nonneg (weight_nonneg C hC n) (by positivity)
  · intro n
    have hb : weight C n ≤ C (k + 1) / ((2 : ℝ) ^ n) ^ (k + 1) :=
      ciInf_le ⟨0, forall_mem_range.mpr fun j => div_nonneg (hC j) (by positivity)⟩ (k + 1)
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_
    rw [pow_succ, pow_succ, mul_pow, div_pow, one_pow]
    field_simp

private def dyadicTerm (g : SchwartzMap E ℝ) (n : ℕ) (x : E) : ℝ :=
  weight C n • g (((2 : ℝ) ^ (n + 1))⁻¹ • x)

private theorem dyadicTerm_smooth (g : SchwartzMap E ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (dyadicTerm C g n) := by
  unfold dyadicTerm
  have h : ContDiff ℝ ∞ (fun x : E => ((2 : ℝ) ^ (n + 1))⁻¹ • x) := contDiff_const.smul contDiff_id
  exact contDiff_const.mul ((g.smooth ⊤).comp h)

include hC in
private theorem dyadicTerm_bound (g : SchwartzMap E ℝ) (k j n : ℕ) (x : E) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (dyadicTerm C g n) x‖ ≤
      weight C n * ((2 : ℝ) ^ (n + 1)) ^ k * SchwartzMap.seminorm ℝ k j g := by
  let r := (2 : ℝ) ^ (n + 1)
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hg : ContDiff ℝ j (fun z : E => g (r⁻¹ • z)) :=
    (g.smooth j).comp (contDiff_const.smul contDiff_id)
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (fun z => weight C n • g (r⁻¹ • z)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' hg.contDiffAt,
    iteratedFDeriv_comp_const_smul _ (g.smooth j), norm_smul, norm_smul,
    Real.norm_of_nonneg (weight_nonneg C hC n), Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹ ^ j)]
  have h₁ : r⁻¹ ^ j ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hr)
  have he : ‖x‖ ^ k = r ^ k * ‖r⁻¹ • x‖ ^ k := by
    rw [← mul_pow, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹),
      ← mul_assoc, mul_inv_cancel₀ hr'.ne', one_mul]
  rw [he]
  have h₀ := weight_nonneg C hC n
  calc
    _ ≤ r ^ k * ‖r⁻¹ • x‖ ^ k * (weight C n *
        (1 * ‖iteratedFDeriv ℝ j g (r⁻¹ • x)‖)) := by gcongr
    _ = weight C n * r ^ k * (‖r⁻¹ • x‖ ^ k * ‖iteratedFDeriv ℝ j g (r⁻¹ • x)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℝ k j g _) (by positivity)

include hC in
private theorem dyadicTerm_sum (g : SchwartzMap E ℝ) :
    ∃ ψ : SchwartzMap E ℝ, ∀ x, HasSum (fun n => dyadicTerm C g n x) (ψ x) := by
  let v := fun k j n : ℕ => weight C n * ((2 : ℝ) ^ (n + 1)) ^ k *
    SchwartzMap.seminorm ℝ k j g
  have hv (k j : ℕ) : Summable (v k j) := (summable_weight C hC k).mul_right _
  have h₀ (j n : ℕ) (x : E) : ‖iteratedFDeriv ℝ j (dyadicTerm C g n) x‖ ≤ v 0 j n := by
    simpa only [v, pow_zero, one_mul] using dyadicTerm_bound C hC g 0 j n x
  have hs : ContDiff ℝ ∞ (fun x => ∑' n, dyadicTerm C g n x) :=
    contDiff_tsum (dyadicTerm_smooth C g) (fun j _ => hv 0 j) (fun j n x _ => h₀ j n x)
  refine ⟨⟨_, hs, ?_⟩, fun x => ?_⟩
  · intro k j
    refine ⟨∑' n, v k j n, fun x => ?_⟩
    rw [iteratedFDeriv_tsum_apply (dyadicTerm_smooth C g) (fun l _ => hv 0 l)
      (fun l n x _ => h₀ l n x) (by exact_mod_cast le_top)]
    have ht := Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => h₀ j n x) (hv 0 j)
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ht) (by positivity)).trans ?_
    rw [← tsum_mul_left]
    exact (ht.mul_left _).tsum_le_tsum (fun n => dyadicTerm_bound C hC g k j n x) (hv k j)
  · have ht : Summable (fun n => dyadicTerm C g n x) := by
      refine Summable.of_norm_bounded (hv 0 0) fun n => ?_
      simpa only [norm_iteratedFDeriv_zero] using h₀ 0 n x
    exact ht.hasSum

include hC in
/-- One bump sum dominates every scalar value satisfying the prescribed estimates. -/
theorem exists_majorant [FiniteDimensional ℝ E] :
    ∃ ψ : SchwartzMap E ℝ, ∀ (x : E) (v : ℝ), 0 ≤ v →
      (∀ k, (1 + ‖x‖) ^ k * v ≤ C k) → v ≤ ψ x := by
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
  obtain ⟨ψ, hψ⟩ := dyadicTerm_sum C hC b
  refine ⟨ψ, fun x v hv hvC => ?_⟩
  obtain ⟨n, hl, hu⟩ := exists_nat_pow_near (show 1 ≤ 1 + ‖x‖ by simp) (show (1 : ℝ) < 2 by norm_num)
  have hb : ∀ i, 0 ≤ dyadicTerm C b i x := fun i =>
    mul_nonneg (weight_nonneg C hC i) (mul_nonneg (by norm_num) (hn (Set.mem_range_self _)).1)
  have hsingle : dyadicTerm C b n x ≤ ψ x := by
    simpa using sum_le_hasSum ({n} : Finset ℕ) (fun i _ => hb i) (hψ x)
  have hw : v ≤ weight C n := by
    apply le_ciInf
    intro k
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl k) hv) (hvC k)
  refine hw.trans (le_trans ?_ hsingle)
  · unfold dyadicTerm
    rw [smul_eq_mul]
    apply le_mul_of_one_le_right (weight_nonneg C hC n)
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

end RapidEnvelope

/-- Uniform rapid decay at the positions `p i` gives a single Schwartz majorant,
with no continuity or countability condition on the index set. -/
theorem exists_schwartz_majorant_of_decay [FiniteDimensional ℝ E] {ι : Type*}
    (p : ι → E) (f : ι → ℂ)
    (h : ∀ k : ℕ, ∃ M : ℝ, ∀ i, (1 + ‖p i‖) ^ k * ‖f i‖ ≤ M) :
    ∃ φ : SchwartzMap E ℂ, ∀ i, ‖f i‖ ≤ ‖φ (p i)‖ := by
  choose M hM using h
  obtain ⟨ψ, hψ⟩ := RapidEnvelope.exists_majorant (E := E) (fun k => max (M k) 0)
    (fun k => le_max_right _ _)
  refine ⟨ψ.postcompCLM Complex.ofRealCLM, fun i => ?_⟩
  change ‖f i‖ ≤ ‖(ψ (p i) : ℂ)‖
  rw [Complex.norm_real]
  exact (hψ (p i) _ (norm_nonneg _) (fun k => le_max_of_le_left (hM k i))).trans
    (Real.le_norm_self _)

end Langlands.Global.WeilSiegel
