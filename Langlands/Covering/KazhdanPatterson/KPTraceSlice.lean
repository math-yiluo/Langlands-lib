import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Varying one place in a summable trace comparison -/

namespace Langlands.KazhdanPatterson

open Filter Topology

/-- The nonzero terms of a summable family with a gap at zero are finite in number. -/
theorem finite_trace_support {ι : Type} {a : ι → ℂ} (ha : Summable a)
    {δ : ℝ} (hδ : 0 < δ) (hg : ∀ i, a i ≠ 0 → δ ≤ ‖a i‖) :
    (Function.support a).Finite := by
  have h : ∀ᶠ i in cofinite, ‖a i‖ < δ := by
    simpa using ha.tendsto_cofinite_zero.norm.eventually (gt_mem_nhds (by simpa using hδ : ‖(0 : ℂ)‖ < δ))
  exact (eventually_cofinite.mp h).subset fun i hi => not_lt.mpr (hg i hi)

/-- In particular, multiplicities times nonnegative integral projector traces
can contribute at only finitely many indices for a fixed projector. -/
theorem finite_integral_trace_support {ι : Type} {a : ι → ℂ} (ha : Summable a)
    (hg : ∀ i, ∃ m : ℕ, a i = m) : (Function.support a).Finite := by
  apply finite_trace_support ha zero_lt_one
  intro i hi
  obtain ⟨m, hm⟩ := hg i
  rw [hm, Complex.norm_natCast]
  have hm0 : m ≠ 0 := fun h => hi (by simp [hm, h])
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0

private theorem trace_prod_update {V : Type} [Fintype V] [DecidableEq V] {F : V → Type}
    (t : ∀ v, F v → ℂ) (w : V) (x : ∀ v, F v) (y : F w) :
    (∏ v, t v (Function.update x w y v)) =
      (∏ v ∈ Finset.univ.erase w, t v (x v)) * t w y := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w), Function.update_self, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun v hv => by rw [Function.update_of_ne (Finset.mem_erase.mp hv).1]

/-- The test space at a place can consist of pairs of matching functions with
any additional local support or vanishing constraints. -/
def KPTraceSliceStatement : Prop :=
  ∀ {V ι : Type} [Fintype V] [DecidableEq V] {F : V → Type}
    (t : ∀ v, F v → ℂ) (T : ι → ∀ v, F v → ℂ) (C : ℂ), C ≠ 0 →
    (∀ x : ∀ v, F v, Summable (fun i => ∏ v, T i v (x v)) ∧
      (∏ v, t v (x v)) = C * ∑' i, ∏ v, T i v (x v)) →
    ∀ (w : V) (x : ∀ v, F v), (∀ v, v ≠ w → t v (x v) ≠ 0) →
      let c := ∏ v ∈ Finset.univ.erase w, t v (x v)
      let m := fun i => ∏ v ∈ Finset.univ.erase w, T i v (x v)
      c ≠ 0 ∧ C / c ≠ 0 ∧ ∀ y : F w, Summable (fun i => m i * T i w y) ∧
        t w y = C / c * ∑' i, m i * T i w y ∧
        (t w y ≠ 0 → ∃ i, m i ≠ 0 ∧ T i w y ≠ 0) ∧
        ((∀ i, ∃ k : ℕ, m i * T i w y = k) →
          ∃ s : Finset ι, (∀ i, i ∈ s ↔ m i ≠ 0 ∧ T i w y ≠ 0) ∧
            t w y = C / c * ∑ i ∈ s, m i * T i w y)

theorem kpTraceSlice : KPTraceSliceStatement := by
  intro V ι _ _ F t T C hC h w x hx c m
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v hv => hx v (Finset.mem_erase.mp hv).1
  refine ⟨hc, div_ne_zero hC hc, fun y => ?_⟩
  have he := h (Function.update x w y)
  simp_rw [trace_prod_update] at he
  have hs : Summable (fun i => m i * T i w y) := he.1
  have ht : t w y = C / c * ∑' i, m i * T i w y := by
    rw [div_mul_eq_mul_div, eq_div_iff hc, mul_comm]
    exact he.2
  refine ⟨hs, ht, ?_, ?_⟩
  · intro hn
    by_contra! hzero
    have hz (i : ι) : m i * T i w y = 0 := by
      by_cases hi : m i = 0
      · rw [hi, zero_mul]
      · rw [hzero i hi, mul_zero]
    exact hn (by simp [ht, hz])
  · intro hg
    let hf := finite_integral_trace_support hs hg
    refine ⟨hf.toFinset, ?_, ?_⟩
    · intro i
      simp [Function.mem_support]
    · rw [ht, tsum_eq_sum (s := hf.toFinset)]
      intro i hi
      exact not_ne_iff.mp fun hne => hi (hf.mem_toFinset.mpr hne)

end Langlands.KazhdanPatterson
