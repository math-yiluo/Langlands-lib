import Langlands.Representation.RealReductive.Vogan.BlockRealComplexLevi
import Langlands.Representation.RealReductive.ReductiveRealizationSubgroups
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup

/-! # The real Levi of a refined paired flag in the merged Levi coordinates -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Langlands.GroupScheme.GeneralLinear
open private blockRealUpperLie blockReal_mem_normalizer from
  Langlands.Representation.RealReductive.Vogan.BlockRealThetaParabolic
open private complexLeviDouble from Langlands.Representation.RealReductive.Vogan.BlockRealComplexLevi
open private subgroupEquiv from Langlands.Representation.RealReductive.ReductiveRealizationSubgroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {r : ℕ}

local notation "I" => Fin (r + r)
local notation "Mat" => Matrix (Fin r) (Fin r) ℂ
local notation "idx" => (finSumFinEquiv : Fin r ⊕ Fin r ≃ I)
local notation "σ" => mergedComplexLeviPairing r
local notation "hσ" => mergedComplexLeviPairing_involutive r
local notation "e" => mergedComplexLeviGrade r

/-- Refine the positive block by the grades `s` and its conjugate by the opposite grades. -/
def refinedComplexLeviGrade (s : Fin r → ℤ) (i : I) : ℤ :=
  ((idx).symm i).elim s (fun j => -s j)

theorem refinedComplexLeviGrade_reversed (s : Fin r → ℤ) (i : I) :
    refinedComplexLeviGrade s (σ i) = -refinedComplexLeviGrade s i := by
  obtain ⟨i, rfl⟩ := (idx).surjective i
  cases i <;> simp [mergedComplexLeviPairing, refinedComplexLeviGrade,
    -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]

private theorem complexLeviDoubleChart_apply (X : Mat) (i j : Fin r ⊕ Fin r) :
    complexLeviDoubleChart r X (idx i) (idx j) =
      Matrix.fromBlocks X 0 0 (X.map (starRingEnd ℂ)) i j := by
  change ((Matrix.reindexAlgEquiv ℂ ℂ idx) (Matrix.fromBlocks X 0 0 (X.map (starRingEnd ℂ)))) _ _ = _
  simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]

private theorem complexLeviDoubleChart_mem_refinement (s : Fin r → ℤ) (X : Mat) :
    (∀ i j, refinedComplexLeviGrade s i ≠ refinedComplexLeviGrade s j →
      complexLeviDoubleChart r X i j = 0) ↔ ∀ i j, s i ≠ s j → X i j = 0 := by
  constructor
  · intro h i j hij
    have h' := h (idx (Sum.inl i)) (idx (Sum.inl j)) (by
      simpa [refinedComplexLeviGrade, -finSumFinEquiv_apply_left] using hij)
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
        simpa [refinedComplexLeviGrade, -finSumFinEquiv_apply_left] using hij
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j => rfl
      | inr j =>
        rw [Matrix.fromBlocks_apply₂₂, Matrix.map_apply]
        have hne : s i ≠ s j := by
          simpa [refinedComplexLeviGrade, -finSumFinEquiv_apply_right] using hij
        rw [h i j hne, map_zero]

private theorem complexLevi_support_of_refinement (s : Fin r → ℤ) (hs : ∀ i, 0 < s i)
    {i j : I} (h : e i ≠ e j) : refinedComplexLeviGrade s i ≠ refinedComplexLeviGrade s j := by
  obtain ⟨i, rfl⟩ := (idx).surjective i
  obtain ⟨j, rfl⟩ := (idx).surjective j
  cases i <;> cases j <;> simp only [mergedComplexLeviGrade, refinedComplexLeviGrade,
    Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] at h ⊢
  · exact (h rfl).elim
  · exact ne_of_gt (lt_trans (neg_neg_of_pos (hs _)) (hs _))
  · exact ne_of_lt (lt_trans (neg_neg_of_pos (hs _)) (hs _))
  · exact (h rfl).elim

private theorem normalizer_refinement_le (s : Fin r → ℤ) (hs : ∀ i, 0 < s i) :
    (glReal (r + r)).complexLieNormalizer (blockRealUpperLie σ hσ (refinedComplexLeviGrade s)) ≤
      (glReal (r + r)).complexLieNormalizer (blockRealUpperLie σ hσ e) := by
  intro g hg
  rw [blockReal_mem_normalizer _ _ _ (refinedComplexLeviGrade_reversed s)] at hg
  apply (blockReal_mem_normalizer _ _ _ (mergedComplexLeviGrade_reversed r) g).mpr
  exact (mem_blockLeviSubgroup ℂ e).mpr fun i j h =>
    (mem_blockLeviSubgroup ℂ (refinedComplexLeviGrade s)).mp hg i j
      (complexLevi_support_of_refinement s hs h)

/-- The Levi of a refined paired flag is the complex block diagonal group
in the merged Levi coordinates. -/
def BlockRealRefinedComplexLeviStatement : Prop :=
  ∀ (r : ℕ) (s : Fin r → ℤ), (∀ i, 0 < s i) →
    ∀ Q : VoganThetaParabolic (glReal (r + r)),
      (∀ X, X ∈ Q.lie ↔ Matrix.BlockTriangular
        (glRealPairedLieMatrix (mergedComplexLeviPairing r) (mergedComplexLeviPairing_involutive r) X)
        (OrderDual.toDual ∘ refinedComplexLeviGrade s)) →
      Nonempty (blockLeviSubgroup ℂ s ≃ₜ* (glReal (r + r)).complexLieNormalizer Q.lie)

theorem blockRealRefinedComplexLevi : BlockRealRefinedComplexLeviStatement := by
  intro r s hs Q hQ
  let pair := mergedComplexLeviPairing r
  let hPair := mergedComplexLeviPairing_involutive r
  let coarseGrade := mergedComplexLeviGrade r
  let e₀ := refinedComplexLeviGrade s
  let R := glReal (r + r)
  obtain ⟨M, hM, _⟩ := blockRealThetaParabolic (r + r) pair hPair coarseGrade (mergedComplexLeviGrade_reversed r)
  have hQEq : Q.lie = blockRealUpperLie pair hPair e₀ := by
    ext X
    exact hQ X
  have hMEq : M.lie = blockRealUpperLie pair hPair coarseGrade := by
    ext X
    exact hM X
  have hLe : R.complexLieNormalizer Q.lie ≤ R.complexLieNormalizer M.lie := by
    rw [hQEq, hMEq]
    exact normalizer_refinement_le s hs
  let f := mergedComplexLeviEquiv r M hM
  have hf (g : Langlands.GeneralLinear r ℂ) :
      f g ∈ (R.complexLieNormalizer Q.lie).subgroupOf (R.complexLieNormalizer M.lie) ↔
        g ∈ blockLeviSubgroup ℂ s := by
    let g' : Langlands.GeneralLinear (r + r) ℝ := f g
    change g' ∈ R.complexLieNormalizer Q.lie ↔ _
    rw [hQEq, blockReal_mem_normalizer _ _ _ (refinedComplexLeviGrade_reversed s),
      mem_blockLeviSubgroup, mem_blockLeviSubgroup]
    change (∀ i j, e₀ i ≠ e₀ j → (glRealPairedMatrixUnit pair hPair g' :
      Matrix (Fin (r + r)) (Fin (r + r)) ℂ) i j = 0) ↔ _
    rw [show (glRealPairedMatrixUnit pair hPair g' : Matrix (Fin (r + r)) (Fin (r + r)) ℂ) =
      complexLeviDoubleChart r (g : Matrix (Fin r) (Fin r) ℂ) from
        mergedComplexLeviEquiv_pairedMatrix r M hM g]
    exact complexLeviDoubleChart_mem_refinement s _
  exact ⟨(subgroupEquiv f hf).trans (Subgroup.subgroupOfContinuousMulEquivOfLe hLe)⟩

#check BlockRealRefinedComplexLeviStatement

end Langlands.RealReductive
