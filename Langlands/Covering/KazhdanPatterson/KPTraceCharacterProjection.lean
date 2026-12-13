import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Restriction to compatible characters in a summable trace identity -/

namespace Langlands.KazhdanPatterson

open Filter Topology

private theorem midpoint_lt_one {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    ‖(1 + z) / 2‖ < 1 := by
  have h : ¬ SameRay ℝ (1 : ℂ) z := fun h => hne (h.eq_of_norm_eq (by rw [norm_one, hz])).symm
  have h' := norm_add_lt_of_not_sameRay h
  rw [norm_one, hz] at h'
  rw [norm_div, Complex.norm_ofNat]
  linarith

variable {X ι J : Type} (L : X → ℂ) (a : X → ι → ℂ) (χ : J → ι → ℂ)
  (hu : ∀ j i, ‖χ j i‖ = 1)
  (ht : ∀ j x, ∃ y, L y = L x ∧ ∀ i, a y i = χ j i * a x i)
  (hs : ∀ x, Summable (a x))

include hu ht hs in
private theorem restrict_one_phase (s : Set ι) (h : ∀ x, L x = ∑' i, s.indicator (a x) i)
    (j : J) (x : X) : L x = ∑' i, (s ∩ {i | χ j i = 1}).indicator (a x) i := by
  classical
  let d := fun i => (1 + χ j i) / 2
  have hd (i : ι) : ‖d i‖ ≤ 1 := by
    by_cases hi : χ j i = 1
    · norm_num [d, hi]
    exact (midpoint_lt_one (hu j i) hi).le
  let b := fun (n : ℕ) (y : X) i => d i ^ n * s.indicator (a y) i
  have hb (n : ℕ) (y : X) (i : ι) : ‖b n y i‖ ≤ ‖a y i‖ := by
    by_cases hi : i ∈ s
    · simp only [b, Set.indicator_of_mem hi, norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hd i))
    · simp [b, hi]
  have he (n : ℕ) (y : X) : L y = ∑' i, b n y i := by
    induction n generalizing y with
    | zero => simpa [b] using h y
    | succ n ih =>
      obtain ⟨z, hz, hzy⟩ := ht j y
      have e (i : ι) : b (n + 1) y i = (b n y i + b n z i) / 2 := by
        by_cases hi : i ∈ s
        · simp only [b, Set.indicator_of_mem hi, pow_succ, hzy, d]
          ring
        · simp [b, hi]
      have hb' (w : X) : Summable (b n w) := Summable.of_norm_bounded (hs w).norm (hb n w)
      simp_rw [e]
      rw [tsum_div_const, (hb' y).tsum_add (hb' z), ← ih y, ← ih z, hz]
      ring
  have htend (i : ι) : Tendsto (fun n => b n x i) atTop
      (𝓝 ((s ∩ {i | χ j i = 1}).indicator (a x) i)) := by
    by_cases hi : χ j i = 1
    · have hdi : d i = 1 := by norm_num [d, hi]
      simp [b, hdi, Set.indicator, hi]
    have hp : Tendsto (fun n : ℕ => d i ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (midpoint_lt_one (hu j i) hi)
    simpa [b, hi] using hp.mul_const (s.indicator (a x) i)
  have hh := tendsto_tsum_of_dominated_convergence (hs x).norm htend
    (Eventually.of_forall fun n => hb n x)
  simp_rw [← fun n => he n x] at hh
  exact tendsto_nhds_unique tendsto_const_nhds hh

/-- A summable identity on tests descends to the indices on which every phase is trivial
if the corresponding changes of tests preserve the left side. -/
def KPTraceCharacterProjectionStatement : Prop :=
  ∀ {X ι J : Type} (L : X → ℂ) (a : X → ι → ℂ) (χ : J → ι → ℂ),
    (∀ j i, ‖χ j i‖ = 1) →
    (∀ j x, ∃ y, L y = L x ∧ ∀ i, a y i = χ j i * a x i) →
    (∀ x, Summable (a x)) → (∀ x, L x = ∑' i, a x i) →
    ∀ x, L x = ∑' i : {i // ∀ j, χ j i = 1}, a x i.val

theorem kpTraceCharacterProjection : KPTraceCharacterProjectionStatement := by
  classical
  intro X ι J L a χ hu ht hs h x
  let s := fun t : Finset J => {i | ∀ j ∈ t, χ j i = 1}
  have he (t : Finset J) (y : X) : L y = ∑' i, (s t).indicator (a y) i := by
    induction t using Finset.induction_on generalizing y with
    | empty => simpa [s] using h y
    | @insert j t _ ih =>
      have heq : s (insert j t) = s t ∩ {i | χ j i = 1} := by
        ext i
        simp [s, and_comm]
      rw [heq]
      exact restrict_one_phase L a χ hu ht hs (s t) ih j y
  let good := {i | ∀ j, χ j i = 1}
  have htend (i : ι) : Tendsto (fun t => (s t).indicator (a x) i) atTop
      (𝓝 (good.indicator (a x) i)) := by
    apply tendsto_const_nhds.congr'
    by_cases hi : ∀ j, χ j i = 1
    · exact Eventually.of_forall fun t => by simp [s, good, hi]
    · obtain ⟨j, hj⟩ := not_forall.mp hi
      filter_upwards [eventually_ge_atTop ({j} : Finset J)] with t hsub
      have hm : i ∉ s t := fun h => hj (h j (hsub (Finset.mem_singleton_self j)))
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (show i ∉ good from fun h => hj (h j))]
  have hb (t : Finset J) (i : ι) : ‖(s t).indicator (a x) i‖ ≤ ‖a x i‖ := by
    by_cases hi : i ∈ s t <;> simp [hi]
  have hh := tendsto_tsum_of_dominated_convergence (hs x).norm htend (Eventually.of_forall hb)
  simp_rw [← fun t => he t x] at hh
  exact (tendsto_nhds_unique tendsto_const_nhds hh).trans (tsum_subtype good (a x)).symm

end Langlands.KazhdanPatterson
