import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTensorProjection
import Langlands.Representation.RealReductive.Vogan.BlockRealComplexLevi

/-! # The translation projection for one real segment -/
set_option autoImplicit false

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Automorphic.ComplexPlaceParameter

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open VoganThetaParabolic
attribute [local instance 100] LieRing.ofAssociativeRing

namespace SingleTranslation
open private exteriorOccurrences from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationEndpoints

variable {r : ℕ} (hr : 0 < r)
local notation "idx" => (finSumFinEquiv : Fin r ⊕ Fin r ≃ Fin (r + r))
local notation "e" => mergedComplexLeviGrade r
local notation "σ" => mergedComplexLeviPairing r
local notation "hσ" => mergedComplexLeviPairing_involutive r
local notation "he" => mergedComplexLeviGrade_reversed r

/-- The two equal eigenspace blocks of the single complex Levi. -/
abbrev shape : BlockShape (r + r) where
  length := 2
  size := fun _ => r
  positive := fun _ => hr
  sum_eq := by rw [Fin.sum_univ_two]

local notation "B" => shape hr

def half (a : Fin 2) : TranslationSubset (r+r) r :=
  ⟨Finset.univ.map ((B).index a), by change (Finset.univ.map _).card = r; simp [shape]⟩

local notation "S" => half hr 0
local notation "T" => half hr 1

private theorem index_left (i : Fin r) : (B).index 0 i = idx (Sum.inl i) := by
  apply Fin.ext
  simp [BlockShape.index, BlockShape.indexEquiv, finSigmaFinEquiv_apply, shape]
  exact Or.inl (show (Finset.univ : Finset (Fin 0)) = ∅ by simp)

private theorem index_right (i : Fin r) : (B).index 1 i = idx (Sum.inr i) := by
  apply Fin.ext
  simp [BlockShape.index, BlockShape.indexEquiv, finSigmaFinEquiv_apply, shape]
  change (Finset.univ : Finset (Fin 1)).card * r + i.val = i.val + r
  simp [add_comm]

private theorem mem_half (a : Fin 2) (i : Fin (r+r)) :
    i ∈ (half hr a).val ↔ blockIndex B i = a := by
  obtain ⟨⟨b, j⟩, rfl⟩ := (B).indexEquiv.surjective i
  change (B).index b j ∈ Finset.univ.map ((B).index a) ↔ blockIndex B ((B).index b j) = a
  rw [blockIndex_index, Finset.mem_map]
  constructor
  · rintro ⟨l, _, hl⟩
    exact (blockIndex_index B b j).symm.trans ((congrArg (blockIndex B) hl.symm).trans
      (blockIndex_index B a l))
  · rintro rfl
    exact ⟨j, Finset.mem_univ _, rfl⟩

private theorem grade (a : Fin 2) (i : Fin r) :
    e ((B).index a i) = if a = 0 then 1 else -1 := by
  fin_cases a
  · change e ((B).index 0 i) = (1 : ℤ)
    rw [index_left]
    simp [mergedComplexLeviGrade, -finSumFinEquiv_apply_left]
  · change e ((B).index 1 i) = (if (1 : Fin 2) = 0 then 1 else -1)
    rw [index_right]
    simp [mergedComplexLeviGrade, -finSumFinEquiv_apply_right]

theorem disjoint : Disjoint (S).val (T).val := by
  rw [Finset.disjoint_left]
  intro i hi hj
  exact zero_ne_one (((mem_half hr 0 i).mp hi).symm.trans ((mem_half hr 1 i).mp hj))

private theorem grade_eq (i : Fin (r+r)) : translationExtremalGrade S T i = e i := by
  obtain ⟨⟨a, j⟩, rfl⟩ := (B).indexEquiv.surjective i
  change translationExtremalGrade S T ((B).index a j) = e ((B).index a j)
  rw [grade, translationExtremalGrade]
  simp only [mem_half, blockIndex_index B a j]
  fin_cases a <;> simp

theorem grade_order (i j : Fin (r+r)) (h : e j ≤ e i) :
    translationExtremalGrade S T j ≤ translationExtremalGrade S T i := by
  rwa [grade_eq, grade_eq]

local notation "padIdx" => (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)

/-- Reverse each real block and insert two singleton coordinates in the middle. -/
def padded : RealSegmentStringIndex r 1 ≃ (Fin (r+r) ⊕ Fin 2) where
  toFun := Sum.elim (fun i => Sum.inl (idx (Sum.inr i.rev)))
    (Sum.elim (fun j => Sum.inr (padIdx (Sum.inl j)))
    (Sum.elim (fun j => Sum.inr (padIdx (Sum.inr j))) (fun i => Sum.inl (idx (Sum.inl i.rev)))))
  invFun := Sum.elim (fun i => ((idx).symm i).elim
    (fun j => Sum.inr (Sum.inr (Sum.inr j.rev))) (fun j => Sum.inl j.rev))
    (fun i => ((padIdx).symm i).elim (fun j => Sum.inr (Sum.inl j))
      (fun j => Sum.inr (Sum.inr (Sum.inl j))))
  left_inv := by
    rintro (i | j | j | i) <;> simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
  right_inv := by
    rintro (i | i)
    · obtain ⟨j, rfl⟩ := (idx).surjective i
      cases j <;> simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
    · obtain ⟨j, rfl⟩ := (padIdx).surjective i
      cases j <;> simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]

variable (m : ℕ) (b t : ℝ) (c : Fin 2 → ℂ)
local notation "v₀" => (fun _ : Fin m => (S, T))

private theorem weight : realSegmentStringWeight padded v₀ = realSegmentFourCorrections r 1 m 0 := by
  have hw (a : Fin 2) (i : Fin r) : translationIndexWeight v₀ ((B).index a i) =
      if a = 0 then (m : ℝ) else -(m : ℝ) := by
    simp only [translationIndexWeight, exteriorTranslationWeight, exteriorOccurrences,
      mem_half, blockIndex_index B a i]
    fin_cases a <;> simp
  funext x
  rcases x with (i | j | j | i)
  · change translationIndexWeight v₀ (idx (Sum.inr i.rev)) = -(m : ℝ)
    rw [← index_right hr, hw]
    simp
  · exact (neg_zero : -(0 : ℝ) = 0).symm
  · rfl
  · change translationIndexWeight v₀ (idx (Sum.inl i.rev)) = (m : ℝ)
    rw [← index_left hr, hw, ite_eq_left rfl]

private theorem base (h₀ : (c 0).re = b-t-m+1/2) (h₁ : (c 1).re = b+t+m-r+1/2) :
    realSegmentStringBase B c padded (fun _ => b) =
      realSegmentFourStrings r 1 (b+t+m) (b+0+0) (b-0-0) (b-t-m) := by
  funext x
  rcases x with (i | j | j | i)
  · change (c (blockIndex B (idx (Sum.inr i.rev))) - rho (r+r) (idx (Sum.inr i.rev))).re =
      b+t+m-i.val
    rw [← index_right hr, blockIndex_index B 1 i.rev, index_right hr, Complex.sub_re, h₁]
    simp [rho]
    ring
  · change b = b+0+0-j.val
    fin_cases j; simp
  · change b = b-0-0-j.val
    fin_cases j; simp
  · change (c (blockIndex B (idx (Sum.inl i.rev))) - rho (r+r) (idx (Sum.inl i.rev))).re =
      b-t-m-i.val
    rw [← index_left hr, blockIndex_index B 0 i.rev, index_left hr, Complex.sub_re, h₀]
    simp [rho]
    ring

set_option maxHeartbeats 1500000
variable (Q : VoganThetaParabolic (glReal (r+r)))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix (mergedComplexLeviPairing r)
    (mergedComplexLeviPairing_involutive r) X).BlockTriangular
      (OrderDual.toDual ∘ mergedComplexLeviGrade r))
  (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ)
local notation "d" => realSegmentTranslationParabolicDiagonal e σ hσ Q hQ

private theorem singleData (ht : 0 ≤ t) (h₀ : (c 0).re = b-t-m+1/2)
    (h₁ : (c 1).re = b+t+m-r+1/2)
    (hProj : ∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
      blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val))
    (hα : ∀ i, α (Q.projection (d (Pi.single i 1))) = c (blockIndex B i)) :
    RealSegmentTranslationData (m := m) B padded e σ hσ Q hQ α c S T (fun _ => b) b b t 0 0 := by
  have hg (i : Fin (r+r)) : e i = if blockIndex B i = 0 then 1 else -1 := by
    obtain ⟨⟨a, j⟩, rfl⟩ := (B).indexEquiv.surjective i
    change e ((B).index a j) = if blockIndex B ((B).index a j) = 0 then 1 else -1
    rw [blockIndex_index, grade]
  refine ⟨he, hProj, ?_, ?_, hα, ?_, ?_, hr, by decide, le_rfl, ht, by simp [ht], Or.inl rfl,
    by simp [mul_comm], base hr m b t c h₀ h₁, weight hr m, ?_, ?_, ?_⟩
  · intro i j
    rw [hg, hg]
    generalize blockIndex B i = a
    generalize blockIndex B j = l
    fin_cases a <;> fin_cases l <;> simp
  · intro i j
    rw [hg, hg]
    generalize blockIndex B i = a
    generalize blockIndex B j = l
    fin_cases a <;> fin_cases l <;> simp
  · intro i hi j hj
    rw [hg, hg, ite_eq_left ((mem_half hr 0 i).mp hi), ite_eq_right (mt (mem_half hr 0 j).mpr hj)]
    decide
  · intro i hi j hj
    rw [hg, hg, (mem_half hr 1 i).mp hi]
    have hj' := mt (mem_half hr 1 j).mpr hj
    generalize blockIndex B j = a at *
    fin_cases a <;> simp_all
  · intro i j hij
    exact Or.inl ⟨1, i.rev, j.rev, Fin.rev_le_rev.mpr hij,
      congrArg Sum.inl (index_right hr i.rev).symm, congrArg Sum.inl (index_right hr j.rev).symm⟩
  · intro i j _
    exact Or.inr ⟨padIdx (Sum.inl i), padIdx (Sum.inl j), rfl, rfl⟩
  · intro i j _
    exact Or.inr ⟨padIdx (Sum.inr i), padIdx (Sum.inr j), rfl, rfl⟩

local notation "C" => realSegmentExtremalCoefficient (m := m) σ hσ e he Q hQ S T
  (disjoint hr) (grade_order hr)
local notation "F" => realTranslationTensorPair (r+r) r m σ hσ
local notation "χ" => realPairedNormalizedCharacter σ hσ (realSegmentTranslationParameter B c v₀)

variable (D : ModuleRep.{0,0,0} Q.parabolicPair) (j : ℕ)
  (H X : ModuleRep.{0,0,0} (glReal (r+r)).harishChandraPair)

/-- With the two diagonal trace coefficients of a single shifted segment,
translation by the equal-half exterior tensor recovers the induction from
the extremal twist as a central summand. -/
def RealSingleSegmentTranslationStatement : Prop :=
  0 ≤ t → (c 0).re = b-t-m+1/2 → (c 1).re = b+t+m-r+1/2 →
  (∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val)) →
  (∀ i, α (Q.projection (d (Pi.single i 1))) = c (blockIndex B i)) →
  Nonempty (D.Space ≃ₗ[ℂ] ℂ) → (∀ A x, D.lieAction A x = α (Q.projection A) • x) →
  IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j D X →
  IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j
    (D.tensorProduct C (fun _ _ h => Q.intermediateTangent_one h)) H →
  RealSegmentCentralProjection χ H
    (X.tensorProduct F (fun _ _ h => (show (glReal (r+r)).IsPairTangent _ _ from h).1))

theorem realSingleSegmentTranslation :
    RealSingleSegmentTranslationStatement hr m b t c Q hQ α D j H X := by
  intro ht h₀ h₁ hProj hα hl hD hX hH
  have hd := singleData hr m b t c Q hQ α ht h₀ h₁ hProj hα
  exact realSegmentTensorProjection_extremal B padded e σ hσ Q hQ α c S T (fun _ => b)
    b b t 0 0 D j H X he (disjoint hr) (grade_order hr) hd hl hD hX hH

#check RealSingleSegmentTranslationStatement

end SingleTranslation

end Langlands.NormalizedIntertwining.Archimedean
