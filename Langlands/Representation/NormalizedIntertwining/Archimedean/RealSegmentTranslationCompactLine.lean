import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationParabolicLine
import Langlands.Representation.RealReductive.Vogan.ThetaParabolicTensor

/-! # The extremal line for the compact Levi action -/

set_option autoImplicit false

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.RealReductive Langlands.GroupScheme.GeneralLinear
open scoped TensorProduct
open JacquetTranslation
open private translationTensorMatrix from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationModule
open private blockRealUpperLie blockReal_mem_normalizer from
  Langlands.Representation.RealReductive.Vogan.BlockRealThetaParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n p m : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem outside_of_ne_subset (U S : TranslationSubset n p) (h : U ≠ S) :
    ∃ i ∈ U.val, i ∉ S.val := by
  by_contra! hSub
  apply h
  apply Subtype.ext
  exact Finset.eq_of_subset_of_card_le hSub (by rw [U.property, S.property])

private theorem minorMat_eq_zero_of_outside_row (M : Mat) (S U : TranslationSubset n p)
    (hM : ∀ i j, i ∉ S.val → j ∈ S.val → M i j = 0) (h : U ≠ S) :
    minorMat M U S = 0 := by
  obtain ⟨i, hi, hS⟩ := outside_of_ne_subset U S h
  obtain ⟨a, rfl⟩ := (mem_iff_exists_enum U i).mp hi
  rw [minorMat_apply]
  apply Matrix.det_eq_zero_of_row_eq_zero a
  intro b
  exact hM _ _ hS ((mem_iff_exists_enum S _).mpr ⟨b, rfl⟩)

private theorem minorMat_eq_zero_of_outside_col (M : Mat) (T U : TranslationSubset n p)
    (hM : ∀ i j, i ∈ T.val → j ∉ T.val → M i j = 0) (h : U ≠ T) :
    minorMat M T U = 0 := by
  rw [← minorMat_transpose]
  exact minorMat_eq_zero_of_outside_row M.transpose T U (fun i j hi hj => hM j i hj hi) h

private theorem translationTensor_block_action (S T : TranslationSubset n p)
    (g : Langlands.GeneralLinear n ℂ)
    (hS : ∀ i j, i ∉ S.val → j ∈ S.val → (g : Mat) i j = 0)
    (hT : ∀ i j, i ∈ T.val → j ∉ T.val → (↑g⁻¹ : Mat) i j = 0) :
    translationCoordinates n p m (translationTensorRep n p m g
        (translationTensorBasis n p m (fun _ => (S, T)))) =
      (minorMat (g : Mat) S S * minorMat (↑g⁻¹ : Mat) T T) ^ m • translationExtremalVector m S T := by
  classical
  let u : TranslationTensorIndex n p m := fun _ => (S, T)
  let c := minorMat (g : Mat) S S * minorMat (↑g⁻¹ : Mat) T T
  funext v
  change (translationCoordinates n p m (translationTensorRep n p m g
    (translationTensorBasis n p m u))) v = c ^ m * (translationCoordinates n p m
      (translationTensorBasis n p m u)) v
  simp only [translationCoordinates, Module.Basis.equivFun_apply, translationTensorMatrix]
  by_cases hv : v = u
  · subst v
    simp [c, u]
  · have hnot : ∃ j, v j ≠ (S, T) := by
      by_contra! heq
      exact hv (funext heq)
    obtain ⟨j, hj⟩ := hnot
    have hzero : (∏ j, minorMat (g : Mat) (v j).1 S *
        minorMat (↑g⁻¹ : Mat) T (v j).2) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      by_cases h : (v j).1 = S
      · have ht : (v j).2 ≠ T := fun ht => hj (Prod.ext h ht)
        rw [minorMat_eq_zero_of_outside_col _ T _ hT ht, mul_zero]
      · rw [minorMat_eq_zero_of_outside_row _ S _ hS h, zero_mul]
    rw [hzero]
    simp [hv]

/-- A compact Levi factor acts on the extremal line by the exterior minor
and inverse dual exterior minor of the paired matrix. -/
def RealSegmentTranslationCompactLineStatement : Prop :=
  ∀ (n p m : ℕ) (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
    (e : Fin n → ℤ), (∀ i, e (σ i) = -e i) →
    ∀ (Q : VoganThetaParabolic (glReal n)),
      (∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e)) →
    ∀ (S T : TranslationSubset n p),
      (∀ i j, e i = e j → (i ∈ S.val ↔ j ∈ S.val) ∧ (i ∈ T.val ↔ j ∈ T.val)) →
    ∀ (k : Q.levi.group.maximalCompact),
      let g := realTranslationMatrix σ hσ (Q.levi.compactInclusion k)
      ((realTranslationTensorPair n p m σ hσ).groupAction (Q.levi.compactInclusion k))
          (translationExtremalVector m S T) =
        (minorMat (g : Matrix (Fin n) (Fin n) ℂ) S S *
          minorMat (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) T T) ^ m • translationExtremalVector m S T

theorem realSegmentTranslationCompactLine : RealSegmentTranslationCompactLineStatement := by
  intro n p m σ hσ e he Q hQ S T hSets k g
  have hLie : Q.lie = blockRealUpperLie σ hσ e :=
    LieSubalgebra.ext _ _ fun X => hQ X
  have hK : ((Q.levi.compactInclusion k : (glReal n).maximalCompact) : Langlands.GeneralLinear n ℝ) ∈
      (glReal n).complexLieNormalizer (blockRealUpperLie σ hσ e) := by
    rw [← hLie]
    exact k.1.2
  have hg : g ∈ blockLeviSubgroup ℂ e := (blockReal_mem_normalizer σ hσ e he _).mp hK
  have hgi := (blockLeviSubgroup ℂ e).inv_mem hg
  have h := (realSegmentTranslationModule n p m σ hσ).2 (Q.levi.compactInclusion k)
    (translationTensorBasis n p m (fun _ => (S, T)))
  rw [show (realTranslationTensorPair n p m σ hσ).groupAction (Q.levi.compactInclusion k)
      (translationExtremalVector m S T) = translationCoordinates n p m
        (translationTensorRep n p m g (translationTensorBasis n p m (fun _ => (S, T)))) from h]
  apply translationTensor_block_action S T g
  · intro i j hi hj
    exact (mem_blockLeviSubgroup ℂ e).mp hg i j (fun h => hi ((hSets i j h).1.mpr hj))
  · intro i j hi hj
    exact (mem_blockLeviSubgroup ℂ e).mp hgi i j (fun h => hj ((hSets i j h).2.mp hi))

#check RealSegmentTranslationCompactLineStatement

end Langlands.NormalizedIntertwining.Archimedean
