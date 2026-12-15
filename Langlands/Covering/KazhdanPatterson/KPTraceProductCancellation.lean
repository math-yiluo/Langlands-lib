import Batteries.Tactic.OpenPrivate
import Langlands.Covering.KazhdanPatterson.KPTraceProductNorm

/-! # Cancellation in two normalized product comparisons -/

namespace Langlands.KazhdanPatterson

open Finset
open scoped Classical
open private local_kernel product_kernel from
  Langlands.Covering.KazhdanPatterson.KPTraceProductNorm

/-- The extra factor is an unweighted sum on one fixed fibre of the second family. -/
def KPTraceProductCancellationStatement : Prop :=
  ∀ {V : Type} [Fintype V] {I X : V → Type} [∀ v, Fintype (I v)]
    {Y J : Type} [Fintype J] (R : ∀ v, I v → X v → ℂ) (L : ∀ v, X v → ℂ)
    (m : (∀ v, I v) → ℕ) (R₀ : J → Y → ℂ) (L₀ : Y → ℂ) (q : J → ∀ v, I v),
    (∀ v (a : I v → ℂ), (∀ x, ∑ i, a i * R v i x = L v x) → ∑ i, ‖a i‖ ^ 2 = 1) →
    (∀ x : ∀ v, X v, ∏ v, L v (x v) = ∑ i, (m i : ℂ) * ∏ v, R v (i v) (x v)) →
    (∀ (y : Y) (x : ∀ v, X v), L₀ y * ∏ v, L v (x v) =
      ∑ j, R₀ j y * ∏ v, R v (q j v) (x v)) →
    ∃ i, m i = 1 ∧ ∀ y, ∑ j with q j = i, R₀ j y = L₀ y

theorem kpTraceProductCancellation : KPTraceProductCancellationStatement := by
  intro V _ I X _ Y J _ R L m R₀ L₀ q hnorm h hfull
  have hn (v : V) : ∃ t, L v t ≠ 0 := by
    by_contra! hz
    have := hnorm v (fun _ => 0) (fun x => by simp [hz])
    simp at this
  obtain ⟨i, hi, _⟩ := kpTraceProductIsolation R L m hn hnorm h
  obtain ⟨_, c, hc, _⟩ := kpTraceProductNorm R L (fun i => (m i : ℂ)) hn hnorm h
  have hk (v : V) := local_kernel (R v) (L v) (hnorm v) (c v) (hc v)
  refine ⟨i, hi, ?_⟩
  intro y
  let d := fun b : ∀ v, I v => (∑ j, if q j = b then R₀ j y else 0) - L₀ y * m b
  have hd (x : ∀ v, X v) : ∑ b, d b * ∏ v, R v (b v) (x v) = 0 := by
    simp only [d, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, ← h]
    rw [sub_eq_zero, hfull]
    simp_rw [sum_mul]
    rw [sum_comm]
    simp
  have he := product_kernel R (fun v => (hn v).choose) hk i univ d hd
  rw [sum_eq_single i] at he
  · simpa [d, hi, sub_eq_zero, sum_filter] using he
  · intro b _ hb
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hb
    rw [prod_eq_zero (mem_univ v) (ite_eq_right hv), mul_zero]
  · simp

end Langlands.KazhdanPatterson
