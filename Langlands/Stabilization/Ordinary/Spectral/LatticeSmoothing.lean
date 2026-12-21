import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Tactic

/-! # Smoothing rapidly decreasing coefficients on a lattice -/

noncomputable section
set_option autoImplicit false

open Filter
open scoped SchwartzMap ContDiff ENat

namespace Langlands.Stabilization.Ordinary.Spectral

variable {E : Type*} [NormedAddCommGroup E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Rapid decay on a discrete subgroup, with the norm induced by the ambient space. -/
def Rapid {L : Submodule ℤ E} (a : L → ℂ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ i, ‖a i‖ * (1 + ‖i‖) ^ k ≤ C

section Local

variable {L : Submodule ℤ E} {a b : L → ℂ}

theorem Rapid.of_finite (h : (Function.support a).Finite) : Rapid a := by
  classical
  intro k
  let w (i : L) := ‖a i‖ * (1 + ‖i‖) ^ k
  refine ⟨∑ i ∈ h.toFinset, w i, fun i => ?_⟩
  by_cases hi : a i = 0
  · simp only [hi, norm_zero, zero_mul]
    exact Finset.sum_nonneg (fun j _ => by unfold w; positivity)
  · exact Finset.single_le_sum (f := w) (fun j _ => by unfold w; positivity)
      (h.mem_toFinset.mpr hi)

theorem Rapid.add (ha : Rapid a) (hb : Rapid b) : Rapid (fun i => a i + b i) := by
  intro k
  obtain ⟨A, hA⟩ := ha k
  obtain ⟨B, hB⟩ := hb k
  refine ⟨A + B, fun i => ?_⟩
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans
  rw [add_mul]
  exact add_le_add (hA i) (hB i)

/-- Finite character expansions preserve rapid decay. -/
theorem Rapid.sum {ι : Type*} {f : ι → L → ℂ} (s : Finset ι) (c : ι → ℂ)
    (hf : ∀ j ∈ s, Rapid (f j)) : Rapid (fun i => ∑ j ∈ s, c j * f j i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    exact ⟨0, by simp⟩
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    apply Rapid.add _ (ih fun r hr => hf r (Finset.mem_insert_of_mem hr))
    intro k
    obtain ⟨C, hC⟩ := hf j (Finset.mem_insert_self _ _) k
    refine ⟨‖c j‖ * C, fun i => ?_⟩
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _)

end Local

variable [NormedSpace ℝ E]

/-- Every polynomially weighted absolute moment is summable. -/
theorem Rapid.moments [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L]
    {a : L → ℂ} (ha : Rapid a) (k : ℕ) : Summable fun i => ‖a i‖ * (1 + ‖i‖) ^ k := by
  let n := Module.finrank ℤ L + 1
  obtain ⟨C, hC⟩ := ha (k + n)
  refine Summable.of_norm_bounded_eventually
    ((ZLattice.summable_norm_pow_inv L n (Nat.lt_succ_self _)).mul_left C) ?_
  filter_upwards [eventually_cofinite_ne (0 : L)] with i hi
  rw [Real.norm_of_nonneg (by positivity), inv_pow, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (norm_pos_iff.mpr hi) n), mul_assoc]
  refine le_trans ?_ (hC i)
  rw [pow_add _ k n]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg i) (le_add_of_nonneg_left zero_le_one) n)
      (show 0 ≤ (1 + ‖i‖) ^ k by positivity))
    (norm_nonneg _)

section Series

variable {ι : Type*}

private theorem series_schwartz (f : ι → V → ℂ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hbound : ∀ k n : ℕ, ∃ u : ι → ℝ, Summable u ∧
      ∀ i x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (f i) x‖ ≤ u i) :
    ∃ g : 𝓢(V, ℂ), ∀ x, g x = ∑' i, f i x := by
  choose u hu hb using hbound
  have hderiv (n : ℕ) (i : ι) (x : V) (_ : (n : ℕ∞) ≤ ⊤) :
      ‖iteratedFDeriv ℝ n (f i) x‖ ≤ u 0 n i := by simpa using hb 0 n i x
  have hs (n : ℕ) (_ : (n : ℕ∞) ≤ ⊤) := hu 0 n
  refine ⟨⟨fun x => ∑' i, f i x, contDiff_tsum hf hs hderiv, ?_⟩, fun _ => rfl⟩
  intro k n
  refine ⟨∑' i, u k n i, fun x => ?_⟩
  rw [iteratedFDeriv_tsum_apply hf hs hderiv (k := n) le_top x]
  have hd : Summable fun i => ‖iteratedFDeriv ℝ n (f i) x‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hderiv n i x le_top) (hu 0 n)
  apply (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hd) (pow_nonneg (norm_nonneg x) k)).trans
  rw [← tsum_mul_left]
  exact (hd.mul_left _).tsum_le_tsum (fun i => hb k n i x) (hu k n)

/-- Convolution of a Schwartz function with a weighted family of point masses having
all absolute moments finite is again Schwartz. -/
theorem schwartz_translates (g : 𝓢(V, ℂ)) (z : ι → V) (a : ι → ℂ)
    (ha : ∀ k : ℕ, Summable fun i => ‖a i‖ * (1 + ‖z i‖) ^ k) :
    ∃ h : 𝓢(V, ℂ), ∀ x, h x = ∑' i, a i * g (x - z i) := by
  apply series_schwartz (fun i x => a i * g (x - z i))
  · exact fun i => ((g.compSubConstCLM ℝ (z i)).smooth ⊤).const_smul (a i)
  intro k n
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y, (1 + ‖y‖) ^ k * ‖iteratedFDeriv ℝ n g y‖ ≤ C :=
    ⟨_, fun y => SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,n)) le_rfl le_rfl g y⟩
  refine ⟨_, (ha k).mul_right C, fun i x => ?_⟩
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (a i • (fun y => g (y - z i))) x‖ ≤ _
  have hs : ContDiff ℝ n (fun y => g (y - z i)) := (g.compSubConstCLM ℝ (z i)).smooth n
  rw [iteratedFDeriv_const_smul_apply hs.contDiffAt, norm_smul, iteratedFDeriv_comp_sub]
  have hx : ‖x‖ ≤ (1 + ‖z i‖) * (1 + ‖x - z i‖) := by
    nlinarith [norm_sub_norm_le x (z i), mul_nonneg (norm_nonneg (z i)) (norm_nonneg (x - z i))]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx k) (by positivity)).trans
  rw [mul_pow]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (hC (x - z i))
    (show 0 ≤ ‖a i‖ * (1 + ‖z i‖) ^ k by positivity))

end Series

/-- A linear image of a rapidly decreasing lattice family can be summed against
translates in a different real normed space. -/
theorem Rapid.smooth [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L]
    {a : L → ℂ} (ha : Rapid a) (P : E →L[ℝ] V) (g : 𝓢(V, ℂ)) :
    ∃ h : 𝓢(V, ℂ), ∀ x, h x = ∑' i : L, a i * g (x - P i) := by
  apply schwartz_translates g (fun i : L => P i) a
  intro k
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((ha.moments k).mul_left ((1 + ‖P‖) ^ k))
  intro i
  have he : 1 + ‖P i‖ ≤ (1 + ‖P‖) * (1 + ‖i‖) := by
    have hp : ‖P i‖ ≤ ‖P‖ * ‖i‖ := P.le_opNorm i
    nlinarith [norm_nonneg P, norm_nonneg i]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he k) (norm_nonneg (a i))).trans_eq
  rw [mul_pow]
  ring

end Langlands.Stabilization.Ordinary.Spectral
