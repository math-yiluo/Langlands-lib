import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Peaking on the common fibre of finitely many transforms -/

noncomputable section
set_option autoImplicit false

open Filter Topology
open scoped ComplexConjugate

namespace Langlands.Stabilization.Ordinary.Spectral.Multiplier

variable {X I : Type*} [Fintype I]

/-- Squared distance from the tuple of values at the target. -/
def distanceSq (P : I → X → ℂ) (ν x : X) : ℝ :=
  ∑ i, ‖P i x - P i ν‖ ^ 2

theorem distanceSq_eq_zero (P : I → X → ℂ) (ν x : X) :
    distanceSq P ν x = 0 ↔ ∀ i, P i x = P i ν := by
  simp [distanceSq, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _),
    sub_eq_zero]

variable (A : Submodule ℂ (X → ℂ))
  (hmul : ∀ f ∈ A, ∀ g ∈ A, f * g ∈ A)
  (hconj : ∀ f ∈ A, (fun x => conj (f x)) ∈ A)

include hmul hconj in
private theorem distanceSq_sub_mem {P : I → X → ℂ} (hP : ∀ i, P i ∈ A) (ν : X) :
    (fun x => (↑((∑ i, ‖P i ν‖ ^ 2 : ℝ) - distanceSq P ν x) : ℂ)) ∈ A := by
  have each (i : I) : (fun x => (↑(‖P i ν‖ ^ 2 - ‖P i x - P i ν‖ ^ 2 : ℝ) : ℂ)) ∈ A := by
    have h := hconj _ (hP i)
    convert A.sub_mem (A.add_mem (A.smul_mem (conj (P i ν)) (hP i))
      (A.smul_mem (P i ν) h)) (hmul _ (hP i) _ h) using 1
    ext x : 1
    simp only [Complex.ofReal_sub, Complex.ofReal_pow, ← Complex.mul_conj', map_sub,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  convert A.sum_mem (t := Finset.univ) (fun i _ => each i) using 1
  ext x : 1
  simp only [distanceSq, Finset.sum_apply, ← Complex.ofReal_sum, Finset.sum_sub_distrib]

include hmul in
private theorem sub_pow_mem {u : X → ℝ} {b : ℝ}
    (h : (fun x => (↑(u x - b) : ℂ)) ∈ A) (n : ℕ) :
    (fun x => (↑(u x ^ n - b ^ n) : ℂ)) ∈ A := by
  induction n with
  | zero =>
    simp only [pow_zero, sub_self, Complex.ofReal_zero]
    exact A.zero_mem
  | succ n ih =>
    convert A.add_mem (hmul _ ih _ h)
      (A.add_mem (A.smul_mem (b : ℂ) ih) (A.smul_mem ((b : ℂ) ^ n) h)) using 1
    ext x : 1
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_pow, Complex.ofReal_mul, pow_succ]
    ring

private theorem ratio_sq_lt {u b : ℝ} {n : ℕ} (hu : 0 ≤ u) (hu' : u < 1)
    (hn : 0 < n) (hb : b ^ n < 1 / 2) :
    ((u ^ n - b ^ n) / (1 - b ^ n)) ^ 2 < 1 := by
  have hden : 0 < 1 - b ^ n := by linarith
  have h₁ : -1 < (u ^ n - b ^ n) / (1 - b ^ n) := by
    apply (lt_div_iff₀ hden).mpr
    linarith [pow_nonneg hu n]
  have h₂ : (u ^ n - b ^ n) / (1 - b ^ n) < 1 := (div_lt_one hden).mpr
    (sub_lt_sub_right (pow_lt_one₀ hu hu' hn.ne') _)
  nlinarith [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]

include hmul hconj in
/-- Given a nonzero tuple of values at `ν`, there is a real transform in `[0,1]`
whose fibre above `1` is precisely the common fibre of that tuple. The algebra
need not contain the constant function `1`. -/
theorem exists_peak {P : I → X → ℂ} (hP : ∀ i, P i ∈ A)
    (hB : ∀ i, ∃ B : ℝ, ∀ x, ‖P i x‖ ≤ B) (ν : X) (hν : ∃ i, P i ν ≠ 0) :
    ∃ β : X → ℝ, (fun x => (β x : ℂ)) ∈ A ∧
      (∀ x, β x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x, β x = 1 ↔ ∀ i, P i x = P i ν) := by
  choose B hB using hB
  let d := ∑ i, ‖P i ν‖ ^ 2
  have hd : 0 < d := by
    obtain ⟨i, hi⟩ := hν
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by positivity⟩
  let M := d + ∑ i, (B i + B i) ^ 2
  have hdM : d ≤ M := le_add_of_nonneg_right (by positivity)
  have hM : 0 < M := hd.trans_le hdM
  have hD (x : X) : distanceSq P ν x ≤ M := by
    apply le_trans _ (le_add_of_nonneg_left hd.le)
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (hB i x) (hB i ν))) _
  let u := fun x => 1 - distanceSq P ν x / M
  let b := 1 - d / M
  have hb : 0 ≤ b := sub_nonneg.mpr ((div_le_one hM).mpr hdM)
  have hb' : b < 1 := sub_lt_self _ (div_pos hd hM)
  obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hb hb').eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))).exists
  change b ^ n < 1 / 2 at hn'
  have hden : 0 < 1 - b ^ n := by linarith
  let q (x : X) := (u x ^ n - b ^ n) / (1 - b ^ n)
  have hq (x : X) (hx : distanceSq P ν x ≠ 0) : q x ^ 2 < 1 := by
    have hpos : 0 < distanceSq P ν x := lt_of_le_of_ne
      (by unfold distanceSq; positivity) (Ne.symm hx)
    have hu : 0 ≤ u x := sub_nonneg.mpr ((div_le_one hM).mpr (hD x))
    have hu' : u x < 1 := sub_lt_self _ (div_pos hpos hM)
    exact ratio_sq_lt hu hu' hn hn'
  have hq' (x : X) (hx : distanceSq P ν x = 0) : q x ^ 2 = 1 := by
    simp [q, u, hx, div_self hden.ne']
  have hmem : (fun x => (↑(u x - b) : ℂ)) ∈ A := by
    convert A.smul_mem ((M : ℂ)⁻¹) (distanceSq_sub_mem A hmul hconj hP ν) using 1
    ext x : 1
    simp only [u, b, d, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    push_cast
    ring
  have hqmem : (fun x => (q x : ℂ)) ∈ A := by
    convert A.smul_mem ((↑(1 - b ^ n : ℝ) : ℂ)⁻¹)
      (sub_pow_mem A hmul hmem n) using 1
    ext x : 1
    simp only [q, Pi.smul_apply, smul_eq_mul, Complex.ofReal_div]
    rw [div_eq_mul_inv, mul_comm]
  refine ⟨fun x => q x ^ 2, ?_, fun x => ⟨sq_nonneg _, ?_⟩, fun x => ?_⟩
  · simpa only [sq, Complex.ofReal_mul, Pi.mul_def] using hmul _ hqmem _ hqmem
  · by_cases hx : distanceSq P ν x = 0
    · exact (hq' x hx).le
    · exact (hq x hx).le
  · rw [← distanceSq_eq_zero]
    exact ⟨fun h => Classical.byContradiction fun hx => (hq x hx).ne h, hq' x⟩

end Langlands.Stabilization.Ordinary.Spectral.Multiplier
