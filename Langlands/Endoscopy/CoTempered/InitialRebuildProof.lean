import Langlands.Endoscopy.CoTempered.InitialRebuild
import Langlands.Endoscopy.CoTempered.InitialSegmentsProof

/-! # Restoring the pairs at length one -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open scoped Classical

universe u
variable {W : Type u} {φ δ : Multiset (W × ℕ)} {b : W}

/-- The classes processed in the reduction are those occurring at length one. -/
theorem mem_initialOnes : b ∈ initialOnes φ ↔ (b,1) ∈ φ := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
  exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨(b,1), h, rfl⟩)

private theorem split_loss (φ : Multiset (W × ℕ)) (b : W) :
    initialLoss φ b = Multiset.replicate (2 * initialUnits φ b) (b,1) +
      if b ∈ initialPositive φ then removedPair b (initialY φ b) else 0 := by
  by_cases he : b ∈ initialEven φ
  · have h := Multiset.count_pos.mpr (mem_initialEven.mp he).1
    obtain ⟨k,hk⟩ := (mem_initialEven.mp he).2
    have ht : 2 ≤ φ.count (b,1) := by omega
    by_cases hy : 0 < initialY φ b
    · simp only [initialLoss, he, ite_true, initialUnits, initialPositive, Finset.mem_filter,
        hy, and_self, removedPair]
      rw [show 2 * (φ.count (b,1) / 2) - 1 = 2 * (φ.count (b,1) / 2 - 1) + 1 by omega,
        Multiset.replicate_succ, Multiset.cons_add, Multiset.insert_eq_cons, Multiset.add_cons]
    · have hz := Nat.eq_zero_of_not_pos hy
      simp only [initialLoss, he, ite_true, initialUnits, initialPositive, Finset.mem_filter,
        lt_self_iff_false, and_false, ite_false, Nat.sub_zero, add_zero, hz, mul_zero, zero_add]
      rw [← Multiset.replicate_one (b,1), ← Multiset.replicate_add,
        Nat.sub_add_cancel (by omega)]
  · simp [initialLoss, he, initialUnits, initialPositive]

private theorem restore (hp : ∀ b d, (b,1) ∈ φ → (b,d) ∈ φ → Odd d)
    (hl : δ + (∑ b ∈ initialOnes φ, initialLoss φ b) = φ) :
    initialRest φ (initialPositive φ) =
      δ + (∑ b ∈ initialOnes φ, Multiset.replicate (2 * initialUnits φ b) (b,1)) := by
  have hs : initialPositive φ ⊆ initialEven φ := Finset.filter_subset _ _
  have hf : (initialOnes φ).filter (· ∈ initialPositive φ) = initialPositive φ := by
    ext b
    rw [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hb => mem_initialOnes.mpr (mem_initialEven.mp (hs hb)).1
  apply add_right_cancel (b := ∑ b ∈ initialPositive φ, removedPair b (initialY φ b))
  rw [initialRest_add hp _ hs, add_assoc]
  simp_rw [split_loss] at hl
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, hf] at hl
  exact hl.symm

private theorem at_one (hl : δ + (∑ b ∈ initialOnes φ, initialLoss φ b) = φ)
    (hb : (b,1) ∈ φ) : (b,1) ∈ δ ↔ b ∉ initialGaps φ := by
  have hc := congrArg (Multiset.count (b,1)) hl
  rw [Multiset.count_add, Multiset.count_sum', Finset.sum_eq_single_of_mem b
    (mem_initialOnes.mpr hb)] at hc
  · rw [← Multiset.count_pos]
    by_cases he : b ∈ initialEven φ
    · obtain ⟨k,hk⟩ := (mem_initialEven.mp he).2
      have h := Multiset.count_pos.mpr hb
      simp only [initialLoss, he, ite_true, Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_singleton, Prod.mk.injEq, true_and] at hc
      simp only [initialGaps, Finset.mem_sdiff, he, initialPositive, Finset.mem_filter,
        true_and, not_not]
      split at hc <;> omega
    · have hn : ¬ Even (φ.count (b,1)) := fun h => he (mem_initialEven.mpr ⟨hb,h⟩)
      rw [Nat.even_iff] at hn
      simp only [initialLoss, he, ite_false, Multiset.count_replicate_self] at hc
      simp only [initialGaps, Finset.mem_sdiff, he, false_and, not_false_eq_true, iff_true]
      omega
  · intro c _ hne
    by_cases he : c ∈ initialEven φ <;>
      simp [initialLoss, he, Multiset.count_replicate, hne, Ne.symm hne]

/-- The residual parameter of the standard module is the reduced parameter
with pairs restored at length one; only the height-zero even classes are new. -/
theorem initialRebuild : InitialRebuildStatement.{u} := by
  intro W φ δ hp hl
  have hr := restore hp hl
  refine ⟨hr, fun b d => ?_⟩
  by_cases hd : d = 1
  · subst d
    simp only [mem_initialRest_one, and_true]
    by_cases hb : (b,1) ∈ φ
    · rw [at_one hl hb, and_iff_right hb]
    · have hδ : (b,1) ∉ δ := fun h => hb (hl ▸ Multiset.mem_add.mpr (Or.inl h))
      simp [hb, hδ]
  · rw [hr, Multiset.mem_add]
    have hn : (b,d) ∉ ∑ c ∈ initialOnes φ, Multiset.replicate (2 * initialUnits φ c) (c,1) := by
      simp [Multiset.mem_sum, Multiset.mem_replicate, hd]
    simp [hn, hd]

end Langlands.Endoscopy.CoTempered
