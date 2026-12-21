import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # Bounded sequences in a valued field -/

universe u

namespace Langlands.GroupScheme.CharacterAction

/-- Sequences with one upper bound for all their multiplicative valuations. -/
def boundedSequences {L : Type u} [Field L] (O : ValuationSubring L) : Subring (ℕ → L) where
  carrier := {z | ∃ b : O.ValueGroup, ∀ i, O.valuation (z i) ≤ b}
  one_mem' := ⟨1, fun _ => (map_one O.valuation).le⟩
  zero_mem' := ⟨0, fun _ => (map_zero O.valuation).le⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨max a b, fun i => (O.valuation.map_add (x i) (y i)).trans
      (max_le_max (ha i) (hb i))⟩
  neg_mem' := by
    rintro x ⟨a, ha⟩
    exact ⟨a, fun i => (O.valuation.map_neg (x i)).trans_le (ha i)⟩
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, fun i => ?_⟩
    rw [Pi.mul_apply, map_mul]
    exact mul_le_mul' (ha i) (hb i)

/-- Bounded sequences contain integral sequences and are closed under taking
positive roots. In the discrete case the units of the product modulo bounded
units form a divisible group. -/
def BoundedSequencesStatement : Prop :=
  ∀ {L : Type u} [Field L] (O : ValuationSubring L),
    (∀ z : ℕ → L, (∀ i, z i ∈ O) → z ∈ boundedSequences O) ∧
    ∀ n : ℕ, 0 < n →
      (∀ z : ℕ → L, z ^ n ∈ boundedSequences O → z ∈ boundedSequences O) ∧
      (∀ [IsDiscreteValuationRing O] (x : (ℕ → L)ˣ), ∃ y : (ℕ → L)ˣ,
        ((y ^ n * x⁻¹ : (ℕ → L)ˣ) : ℕ → L) ∈ boundedSequences O ∧
        ((x * (y ^ n)⁻¹ : (ℕ → L)ˣ) : ℕ → L) ∈ boundedSequences O)

end Langlands.GroupScheme.CharacterAction
