import Langlands.Stabilization.Geometric.Descent.SL2Pair.RotationLocal
import Langlands.Stabilization.Geometric.Descent.SL2Pair.Orbital

/-! # The first matrix at the split integral levels -/

noncomputable section

open scoped MatrixGroups ValuativeRel CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Matrix

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

set_option backward.isDefEq.respectTransparency false

/-- The first matrix of a section of the product. -/
def firstMatrix (R : Type) [CommRing R] : rationalPoints (group R) →* SL(2, R) :=
  (MonoidHom.fst _ _).comp (coordinates R).toMonoidHom

theorem firstMatrix_changeSection (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    (x : rationalPoints (group R)) :
    firstMatrix A (changeSection R A x) =
      SpecialLinearGroup.map (algebraMap R A) (firstMatrix R x) :=
  congrArg Prod.fst (coordinates_changeSection R A x)

theorem firstMatrix_c (R : Type) [CommRing R] : firstMatrix R (c R) = rotation R :=
  congrArg Prod.fst ((coordinates R).apply_symm_apply (rotation R, 1))

attribute [local instance] completionValuativeRel completionLocalField
attribute [local instance 2000] AtPlace.algebra

theorem integralAt_of_level (v : FinitePlace ℚ) (a : PlaceGroupPoints ℚ (group ℚ) (.inr v))
    (ha : a ∈ splitLevels ℚ (.inr v)) :
    IntegralAt v (firstMatrix (FiniteCompletion ℚ v) (placeComparison ℚ (.inr v) a)) := by
  obtain ⟨s, rfl⟩ := ha
  have he := congrArg (firstMatrix (FiniteCompletion ℚ v))
    (coeffComparison_integral ℚ (FiniteCompletion ℚ v) 𝒪[FiniteCompletion ℚ v] s)
  rw [firstMatrix_changeSection] at he
  apply (congrArg (IntegralAt v) he).mpr
  intro i j
  exact (FiniteCompletion.mem_canonicalIntegers_iff v _).mp
    ((firstMatrix 𝒪[FiniteCompletion ℚ v] s).1 i j).property

theorem firstMatrix_localSection (v : FinitePlace ℚ) (x : rationalPoints (group ℚ)) :
    firstMatrix (FiniteCompletion ℚ v) (placeComparison ℚ (.inr v) (localSection x (.inr v))) =
      SpecialLinearGroup.map (algebraMap ℚ (FiniteCompletion ℚ v)) (firstMatrix ℚ x) := by
  rw [placeComparison_localSection, localization_onPoints]
  exact firstMatrix_changeSection ℚ _ x

theorem integralAt_of_conjugatesOutside (S : Finset (Place ℚ)) (x : rationalPoints (group ℚ))
    (g : AdelicGroupPoints ℚ (group ℚ)) (hg : ConjugatesOutside S (splitLevels ℚ) x g)
    (v : FinitePlace ℚ) (hv : .inr v ∉ S) :
    ∃ a : SL(2, FiniteCompletion ℚ v), IntegralAt v (a⁻¹ *
      SpecialLinearGroup.map (algebraMap ℚ (FiniteCompletion ℚ v)) (firstMatrix ℚ x) * a) := by
  have h := integralAt_of_level v _ (hg (.inr v) hv)
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, firstMatrix_localSection] at h
  refine ⟨(firstMatrix (FiniteCompletion ℚ v)
    (placeComparison ℚ (.inr v) (atPlace ℚ (group ℚ) (.inr v) g)))⁻¹, ?_⟩
  rw [inv_inv]
  exact h

theorem integralAt_rotation (v : FinitePlace ℚ) : IntegralAt v (rotation (FiniteCompletion ℚ v)) := by
  have h := integralAt_of_level v _ (c_mem_splitLevels ℚ (.inr v))
  rwa [firstMatrix_localSection, firstMatrix_c, map_rotation] at h

end Langlands.Stabilization.Geometric.Descent.SL2Pair
