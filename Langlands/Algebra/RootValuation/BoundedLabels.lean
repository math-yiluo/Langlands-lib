import Langlands.Algebra.RootValuation.Coefficients
import Langlands.Algebra.RootValuation.CartanCoefficientsProof
import Mathlib.Basic.Finite.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Finiteness and uniform truncation for root valuation labels -/

namespace Langlands.RootValuation

open Module

/-- Bounded defect gives finitely many integral labels and a common level at which
positive defect contributes at least one extra unit to the total cost. -/
theorem boundedLabels_spec : BoundedLabelsStatement := by
  intro k V I W _ _ _ _ _ _ _ ρ B
  let N := uniformLevel (finrank k V) B
  have bounds (w : W) (m : I → ℕ) (δ : ℕ) (hδ : δ ≤ B)
      (hsum : ∑ i, m i = orderOf w * (2 * δ + conductor (ρ w))) :
      2 * (δ + conductor (ρ w)) < N ∧ ∀ i, m i < orderOf w * N := by
    have hc : conductor (ρ w) ≤ finrank k V := Nat.sub_le _ _
    have hN : 2 * (δ + conductor (ρ w)) < N := by
      unfold N uniformLevel
      omega
    refine ⟨hN, fun i => ?_⟩
    calc
      m i ≤ ∑ j, m j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ = orderOf w * (2 * δ + conductor (ρ w)) := hsum
      _ < orderOf w * N := Nat.mul_lt_mul_of_pos_left (by omega) (orderOf_pos w)
  constructor
  · let forget : (Σ w : W, I → Fin (orderOf w * N)) → W × (I → ℕ) :=
      fun p => (p.1, fun i => (p.2 i).val)
    apply (Set.finite_range forget).subset
    rintro ⟨w, m⟩ ⟨δ, hδ, hsum⟩
    have hm := (bounds w m δ hδ hsum).2
    exact ⟨⟨w, fun i => ⟨m i, hm i⟩⟩, rfl⟩
  · intro w m δ hδ hsum
    obtain ⟨hN, hm⟩ := bounds w m δ hδ hsum
    refine ⟨hN, hm, ?_⟩
    intro α ζ hstr hpos
    have htotal : 0 < ∑ i, m i := by
      rw [hsum]
      exact Nat.mul_pos (orderOf_pos w) (by omega)
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero htotal.ne'
    have hcost := (cartanCoefficients k V I α (ρ w) ζ m (orderOf w * N) hm).2.2.2
      hstr ⟨i, Nat.pos_of_ne_zero hi⟩
    simpa only [← Nat.add_assoc, Nat.add_comm (δ + conductor (ρ w))] using
      Nat.add_le_add_left hcost δ

end Langlands.RootValuation
