import Langlands.Representation.RealReductive.Vogan.BlockRealRefinedComplexLevi

/-! # The real parabolic refinement inside a merged complex Levi -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open private complexLeviDoubleChart_apply from
  Langlands.Representation.RealReductive.Vogan.BlockRealRefinedComplexLevi

variable {r : ℕ}

local notation "I" => Fin (r + r)
local notation "idx" => (finSumFinEquiv : Fin r ⊕ Fin r ≃ I)
local notation "M₀" => Matrix (Fin r) (Fin r) ℂ
local notation "M₁" => Matrix I I ℂ
local notation "σ" => mergedComplexLeviPairing r

/-- Use the same order on both halves of a paired block. The two offsets
keep the halves separated. -/
def parallelComplexLeviGrade (s : Fin r → ℤ) (c : ℤ) (i : I) : ℤ :=
  ((idx).symm i).elim (fun j => s j + c) (fun j => s j - c)

private theorem parallelComplexLeviGrade_pos (s : Fin r → ℤ) (c : ℤ) (i : Fin r) :
    parallelComplexLeviGrade s c (idx (Sum.inl i)) = s i + c := by
  simp only [parallelComplexLeviGrade, Equiv.symm_apply_apply, Sum.elim_inl]

private theorem parallelComplexLeviGrade_neg (s : Fin r → ℤ) (c : ℤ) (i : Fin r) :
    parallelComplexLeviGrade s c (idx (Sum.inr i)) = s i - c := by
  simp only [parallelComplexLeviGrade, Equiv.symm_apply_apply, Sum.elim_inr]

private theorem paired_inl (i : Fin r) : σ (idx (Sum.inl i)) = idx (Sum.inr i) := by
  simp [mergedComplexLeviPairing, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]

private theorem paired_inr (i : Fin r) : σ (idx (Sum.inr i)) = idx (Sum.inl i) := by
  simp [mergedComplexLeviPairing, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]

private theorem real_parabolic_inside_complexLevi (s : Fin r → ℤ) (c : ℤ) (X : M₀) :
    (complexLeviDoubleChart r X).BlockTriangular (OrderDual.toDual ∘ parallelComplexLeviGrade s c) ↔
      X.BlockTriangular (OrderDual.toDual ∘ s) := by
  change (∀ i j, parallelComplexLeviGrade s c i < parallelComplexLeviGrade s c j →
    complexLeviDoubleChart r X i j = 0) ↔ ∀ i j, s i < s j → X i j = 0
  constructor
  · intro h i j hij
    have h' := h (idx (Sum.inl i)) (idx (Sum.inl j)) (by
      rw [parallelComplexLeviGrade_pos, parallelComplexLeviGrade_pos]
      omega)
    rw [complexLeviDoubleChart_apply, Matrix.fromBlocks_apply₁₁] at h'
    exact h'
  · intro h i j hij
    obtain ⟨i, rfl⟩ := (idx).surjective i
    obtain ⟨j, rfl⟩ := (idx).surjective j
    rw [complexLeviDoubleChart_apply]
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        rw [Matrix.fromBlocks_apply₁₁]
        apply h
        rw [parallelComplexLeviGrade_pos, parallelComplexLeviGrade_pos] at hij
        omega
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j => rfl
      | inr j =>
        rw [Matrix.fromBlocks_apply₂₂, Matrix.map_apply]
        rw [parallelComplexLeviGrade_neg, parallelComplexLeviGrade_neg] at hij
        rw [h i j (by omega), map_zero]

private theorem compact_positive_parallel_refinement (s : Fin r → ℤ) (c : ℤ)
    (hGap : ∀ i j, s i - c < s j + c) (X : M₁)
    (hΘ : blockReversalCartan σ X = X) :
    (∀ i j, parallelComplexLeviGrade s c i ≤ parallelComplexLeviGrade s c j → X i j = 0) ↔
      ∀ i j, mergedComplexLeviGrade r i ≤ mergedComplexLeviGrade r j → X i j = 0 := by
  have hCartan (i j : I) : -X (σ j) (σ i) = X i j :=
    congrArg (fun M : M₁ => M i j) hΘ
  constructor
  · intro h i j hij
    obtain ⟨i, rfl⟩ := (idx).surjective i
    obtain ⟨j, rfl⟩ := (idx).surjective j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        by_cases h₁ : s i ≤ s j
        · apply h
          rw [parallelComplexLeviGrade_pos, parallelComplexLeviGrade_pos]
          omega
        · have hz := h (idx (Sum.inr j)) (idx (Sum.inr i)) (by
            rw [parallelComplexLeviGrade_neg, parallelComplexLeviGrade_neg]
            omega)
          have he := hCartan (idx (Sum.inl i)) (idx (Sum.inl j))
          rw [paired_inl, paired_inl, hz, neg_zero] at he
          exact he.symm
      | inr j =>
        simp only [mergedComplexLeviGrade, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] at hij
        omega
    | inr i =>
      cases j with
      | inl j =>
        apply h
        rw [parallelComplexLeviGrade_neg, parallelComplexLeviGrade_pos]
        exact (hGap i j).le
      | inr j =>
        by_cases h₁ : s i ≤ s j
        · apply h
          rw [parallelComplexLeviGrade_neg, parallelComplexLeviGrade_neg]
          omega
        · have hz := h (idx (Sum.inl j)) (idx (Sum.inl i)) (by
            rw [parallelComplexLeviGrade_pos, parallelComplexLeviGrade_pos]
            omega)
          have he := hCartan (idx (Sum.inr i)) (idx (Sum.inr j))
          rw [paired_inr, paired_inr, hz, neg_zero] at he
          exact he.symm
  · intro h i j hij
    obtain ⟨i, rfl⟩ := (idx).surjective i
    obtain ⟨j, rfl⟩ := (idx).surjective j
    cases i <;> cases j
    · exact h _ _ (by simp [mergedComplexLeviGrade, -finSumFinEquiv_apply_left])
    · rw [parallelComplexLeviGrade_pos, parallelComplexLeviGrade_neg] at hij
      exact ((not_lt_of_ge hij) (hGap _ _)).elim
    · exact h _ _ (by simp [mergedComplexLeviGrade, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right])
    · exact h _ _ (by simp [mergedComplexLeviGrade, -finSumFinEquiv_apply_right])

/-- In the merged Levi, the parallel refinement cuts out a real parabolic.
In the ambient algebra its compact nilpotent part is the coarse one. -/
def BlockRealParallelComplexRefinementStatement : Prop :=
  ∀ (r : ℕ) (s : Fin r → ℤ) (c : ℤ),
    (∀ i j, s i - c < s j + c) →
    (∀ X : Matrix (Fin r) (Fin r) ℂ,
      (complexLeviDoubleChart r X).BlockTriangular (OrderDual.toDual ∘ parallelComplexLeviGrade s c) ↔
        X.BlockTriangular (OrderDual.toDual ∘ s)) ∧
    (∀ X : Matrix (Fin (r + r)) (Fin (r + r)) ℂ,
      blockReversalCartan (mergedComplexLeviPairing r) X = X →
      ((∀ i j, parallelComplexLeviGrade s c i ≤ parallelComplexLeviGrade s c j → X i j = 0) ↔
        ∀ i j, mergedComplexLeviGrade r i ≤ mergedComplexLeviGrade r j → X i j = 0))

theorem blockRealParallelComplexRefinement : BlockRealParallelComplexRefinementStatement :=
  fun _ s c hGap => ⟨real_parabolic_inside_complexLevi s c, compact_positive_parallel_refinement s c hGap⟩

#check BlockRealParallelComplexRefinementStatement

end Langlands.RealReductive
