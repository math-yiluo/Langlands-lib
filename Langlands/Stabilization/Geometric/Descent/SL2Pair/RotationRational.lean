import Langlands.Stabilization.Geometric.Descent.SL2Pair.RotationLevels
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

/-! # Recovering the rational conjugacy class of the quarter turn -/

noncomputable section

open scoped MatrixGroups CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Matrix

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] AtPlace.algebra

/-- The second matrix of a section of the product. -/
def secondMatrix (R : Type) [CommRing R] : rationalPoints (group R) →* SL(2, R) :=
  (MonoidHom.snd _ _).comp (coordinates R).toMonoidHom

theorem secondMatrix_changeSection (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    (x : rationalPoints (group R)) :
    secondMatrix A (changeSection R A x) =
      SpecialLinearGroup.map (algebraMap R A) (secondMatrix R x) :=
  congrArg Prod.snd (coordinates_changeSection R A x)

theorem secondMatrix_c (R : Type) [CommRing R] : secondMatrix R (c R) = 1 :=
  congrArg Prod.snd ((coordinates R).apply_symm_apply (rotation R, 1))

theorem secondMatrix_eq_one_of_isConj (K : Type) [Field K] [CharZero K] [Algebra ℚ K]
    (x : rationalPoints (group ℚ)) (hx : IsConj (changeSection ℚ K x) (c K)) :
    secondMatrix ℚ x = 1 := by
  have hx' := (secondMatrix K).map_isConj hx.symm
  rw [secondMatrix_changeSection, secondMatrix_c] at hx'
  obtain ⟨g, he⟩ := isConj_iff.mp hx'
  rw [mul_one, mul_inv_cancel, ← map_one (SpecialLinearGroup.map (n := Fin 2)
    (algebraMap ℚ K))] at he
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  apply (algebraMap ℚ K).injective
  exact congrArg (fun z : SL(2, K) => z.1 i j) he.symm

theorem isConj_c_of_matrices (x : rationalPoints (group ℚ))
    (hf : IsConj (rotation ℚ) (firstMatrix ℚ x)) (hs : secondMatrix ℚ x = 1) :
    IsConj x (c ℚ) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hf
  let y := (coordinates ℚ).symm (g, 1)
  have hy : firstMatrix ℚ y = g := congrArg Prod.fst ((coordinates ℚ).apply_symm_apply (g, 1))
  apply IsConj.symm
  refine isConj_iff.mpr ⟨y, (coordinates ℚ).injective (Prod.ext ?_ ?_)⟩
  · change firstMatrix ℚ (y * c ℚ * y⁻¹) = firstMatrix ℚ x
    rwa [map_mul, map_mul, map_inv, firstMatrix_c, hy]
  · change secondMatrix ℚ (y * c ℚ * y⁻¹) = secondMatrix ℚ x
    rw [map_mul, map_mul, map_inv, secondMatrix_c, hs, mul_one, mul_inv_cancel]

theorem integralAt_of_local_isConj (x : rationalPoints (group ℚ)) (v : FinitePlace ℚ)
    (hx : IsConj (changeSection ℚ (FiniteCompletion ℚ v) x) (c (FiniteCompletion ℚ v))) :
    ∃ a : SL(2, FiniteCompletion ℚ v), IntegralAt v (a⁻¹ *
      SpecialLinearGroup.map (algebraMap ℚ (FiniteCompletion ℚ v)) (firstMatrix ℚ x) * a) := by
  have h := (firstMatrix (FiniteCompletion ℚ v)).map_isConj hx
  rw [firstMatrix_changeSection, firstMatrix_c] at h
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  refine ⟨g⁻¹, ?_⟩
  rw [inv_inv, hg]
  exact integralAt_rotation v

theorem isConj_rotation_real (x : rationalPoints (group ℚ))
    (hx : IsConj (changeSection ℚ Rat.infinitePlace.Completion x)
      (c Rat.infinitePlace.Completion)) :
    IsConj (rotation ℝ) (SpecialLinearGroup.map (algebraMap ℚ ℝ) (firstMatrix ℚ x)) := by
  let K := Rat.infinitePlace.Completion
  let e : K →+* ℝ :=
    (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).toRingHom
  have he (a : SL(2, ℚ)) : SpecialLinearGroup.map e
      (SpecialLinearGroup.map (algebraMap ℚ K) a) = SpecialLinearGroup.map (algebraMap ℚ ℝ) a := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    exact DFunLike.congr_fun (Subsingleton.elim (e.comp (algebraMap ℚ K))
      (algebraMap ℚ ℝ)) (a.1 i j)
  have h := (firstMatrix K).map_isConj hx.symm
  rw [firstMatrix_changeSection, firstMatrix_c, ← map_rotation ℚ K] at h
  have h' := (SpecialLinearGroup.map e).map_isConj h
  rwa [he, he, map_rotation] at h'

variable (h : Hilbert90Statement.{0}) (hr : RestrictedProductStatement.{0}) (S : Finset (Place ℚ))
local notation "G₀" => globalGroup ℚ h hr

theorem isConj_atPlace_of_rationalAt (x : rationalPoints (group ℚ))
    (hx : IsConj ((G₀).rationalAt S () x) ((G₀).rationalAt S () (c ℚ)))
    (v : Place ℚ) (hv : v ∈ S) :
    IsConj (changeSection ℚ (AtPlace ℚ v) x) (c (AtPlace ℚ v)) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hx
  let a : (component (AtPlace ℚ v)).points := g ⟨v, hv⟩
  refine isConj_iff.mpr ⟨a, ?_⟩
  have he := congrFun hg ⟨v, hv⟩
  change a * (componentLocalization ℚ (AtPlace ℚ v)).onPoints x * a⁻¹ =
    (componentLocalization ℚ (AtPlace ℚ v)).onPoints (c ℚ) at he
  rwa [localization_onPoints, localization_onPoints, changeSection_c] at he

set_option maxHeartbeats 600000 in
theorem isConj_c_of_levels (hS : Sum.inl Rat.infinitePlace ∈ S) (x : rationalPoints (group ℚ))
    (hx : IsConj ((G₀).rationalAt S () x) ((G₀).rationalAt S () (c ℚ)))
    (g : AdelicGroupPoints ℚ (group ℚ)) (hg : ConjugatesOutside S (splitLevels ℚ) x g) :
    IsConj x (c ℚ) := by
  have hloc := isConj_atPlace_of_rationalAt h hr S x hx
  have hreal := hloc (.inl Rat.infinitePlace) hS
  refine isConj_c_of_matrices x ?_ (secondMatrix_eq_one_of_isConj _ x hreal)
  refine isConj_rotation_of_local _ ?_ (isConj_rotation_real x hreal)
  intro v
  by_cases hv : Sum.inr v ∈ S
  · exact integralAt_of_local_isConj x v (hloc (.inr v) hv)
  · exact integralAt_of_conjugatesOutside S x g hg v hv

end Langlands.Stabilization.Geometric.Descent.SL2Pair
