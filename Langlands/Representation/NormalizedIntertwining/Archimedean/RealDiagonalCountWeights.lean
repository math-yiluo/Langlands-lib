import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalCountModule
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationParabolicLine

/-! # Weights of translation tensors restricted to one block -/
set_option autoImplicit false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.GeneralLinear LeviTensor
open private indexOrderEmbedding from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealExteriorBlockTranslation
open private exteriorOccurrences exteriorOccurrences_bounds from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationEndpoints
open private translationIndexWeight_bound from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationParabolicLine
open private negativeWeightSum from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationWeights

variable {N : ℕ} (B : BlockShape N) (i : Fin B.length) {d m : ℕ}

private theorem sum_block_indicator (S : Finset (Fin N)) :
    (∑ j, if B.index i j ∈ S then (1 : ℝ) else 0) =
      ((S.filter fun k => B.coordinateBlock k = i).card : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  refine Finset.card_bij (fun j _ => B.index i j) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, coordinateBlock_index B i j⟩
  · exact fun _ _ _ _ h => (indexOrderEmbedding B i).injective h
  · intro k hk
    obtain ⟨⟨l,j⟩,rfl⟩ := B.indexEquiv.surjective k
    obtain ⟨hs,hl⟩ := Finset.mem_filter.mp hk
    change B.coordinateBlock (B.index l j) = i at hl
    rw [coordinateBlock_index] at hl
    subst l
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩, rfl⟩

private theorem sum_block_occurrences (v : Fin m → TranslationSubset N d) :
    (∑ j, exteriorOccurrences (fun a => (v a).val) (B.index i j)) =
      (realDiagonalEntries B i v : ℝ) := by
  unfold exteriorOccurrences realDiagonalEntries
  rw [Finset.sum_comm, Nat.cast_sum]
  exact Finset.sum_congr rfl fun a _ => sum_block_indicator B i (v a).val

/-- The two counts bound the negative part and determine the trace of each
restricted weight. Each coordinate also inherits the ambient bounds. -/
def RealDiagonalCountWeightsStatement : Prop :=
  ∀ {N d m : ℕ} (B : BlockShape N) (i : Fin B.length) (c : ℕ × ℕ)
    (x : TranslationTensorIndex N d m), realDiagonalCounts B i x = c →
    let w := fun j => translationIndexWeight x (B.index i j)
    (∀ j, -(m : ℝ) ≤ w j ∧ w j ≤ m) ∧ negativeWeightSum w ≤ c.2 ∧
      (∑ j, w j) = (c.1 : ℝ) - c.2

theorem realDiagonalCountWeights : RealDiagonalCountWeightsStatement := by
  intro N d m B i c x hc
  subst c
  refine ⟨fun j => translationIndexWeight_bound x _, ?_, ?_⟩
  · change _ ≤ (realDiagonalEntries B i (Prod.snd ∘ x) : ℝ)
    rw [← sum_block_occurrences]
    refine Finset.sum_le_sum fun j _ => max_le ?_ ?_
    · exact (exteriorOccurrences_bounds (fun a => (x a).2.val) (B.index i j)).1
    · simp only [translationIndexWeight, exteriorTranslationWeight, Function.comp_apply,neg_sub]
      exact sub_le_self _ (exteriorOccurrences_bounds (fun a => (x a).1.val) (B.index i j)).1
  · change _ = (realDiagonalEntries B i (Prod.fst ∘ x) : ℝ) - realDiagonalEntries B i (Prod.snd ∘ x)
    rw [← sum_block_occurrences, ← sum_block_occurrences, ← Finset.sum_sub_distrib]
    rfl

#check RealDiagonalCountWeightsStatement
#check realDiagonalCountWeights
end Langlands.NormalizedIntertwining.Archimedean
