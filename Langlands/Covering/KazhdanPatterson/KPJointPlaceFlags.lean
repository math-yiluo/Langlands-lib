import Langlands.Covering.KazhdanPatterson.KPJointSplitPlaceAbel
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanWindow
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanBorelCoordinates
import Langlands.TraceFormula.GeneralLinearBaseChangeLocal
import Langlands.Global.AdelicLocalApproximation

/-! # The simple-root height on a local matrix -/
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj NNReal Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
open Langlands.TraceFormula Langlands.Global.RestrictionSplitCentre
open Langlands.QuotientIntegration NumberField
variable (F : Type) [Field F] [NumberField F]
local notation "𝕜" => CommRingCat.of F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) 𝕜
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
local notation "hi" => (StandardParabolicFamily.maximalSplit 𝓕)
local notation "D" => (StandardParabolicFamily.coroots 𝓕)
local notation "α₀" => Subtype.val (borelRoot F)
local notation "Y" => corootVector D α₀
local notation "e" => adelicHomeomorph F 2
local notation "δ" => diagonalMatrixUnits (n := Fin 2) (Adeles F)
attribute [local irreducible] family
variable {K : Subgroup (AdelicGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family F 2).i (family F 2).ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F (family F 2).i (family F 2).ν ∅))
local notation "z₀" => placeCutoffCoordinate hi hK hρ α₀ Y
open Langlands.Global.HeckeFunctionalEquation Langlands.Global.AdelicLocalApproximation
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits_val)
variable (v : Place F)
local notation "R" => placeCompletion F v
local notation "M" => Langlands.GeneralLinear 2 R
local notation "π₀" => adeleProjection F v
local notation "π₁" => Units.map (π₀).toMonoidHom
local notation "δ₀" => diagonalMatrixUnits (n := Fin 2) R

/-- Project an adelic group point to its matrix at one place. -/
def abelPlaceMatrix : H →ₜ* M where
  toMonoidHom := (localGLHomeomorph F 2 v).toMonoidHom.comp (atPlace F G v).toMonoidHom
  continuous_toFun := (localGLHomeomorph F 2 v).continuous.comp (atPlace F G v).continuous

/-- Extend a matrix by the identity away from the chosen place. -/
def abelSingleMatrix : M →ₜ* H where
  toMonoidHom := (ofPlace F G v).comp (localGLHomeomorph F 2 v).symm.toMonoidHom
  continuous_toFun := (continuous_ofPlace F G v).comp (localGLHomeomorph F 2 v).symm.continuous

local notation "m" => abelPlaceMatrix F v
local notation "i₀" => abelSingleMatrix F v

theorem abelSingleMatrix_place (x : H) : i₀ (m x) = placePart F G v x := by
  change ofPlace F G v ((localGLHomeomorph F 2 v).symm ((localGLHomeomorph F 2 v)
    (atPlace F G v x))) = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  rfl

theorem abelPlaceMatrix_entry (g : AdelicGL F 2) (i j : Fin 2) :
    (m ((e).symm g)).val i j = π₀ (g.val i j) := by
  have he (x : H) : Matrix.GeneralLinearGroup.map (π₀).toRingHom ((e) x) = m x :=
    (GroupScheme.GeneralLinear.affinePointsEquiv_naturality (n := Fin 2) («R» := 𝕜)
      (CommAlgCat.ofHom (π₀)) x).symm
  rw [← he,ContinuousMulEquiv.apply_symm_apply]
  rfl

theorem abelPlaceMatrix_shear (t : Adeles F) : m ((e).symm (splitShear t)) = splitShear (π₀ t) := by
  apply Units.ext
  ext i j
  rw [abelPlaceMatrix_entry]
  fin_cases i <;> fin_cases j <;> simp [splitShear]

theorem abelPlaceMatrix_diagonal (u : Fin 2 → Ideles F) :
    m ((e).symm (δ u)) = δ₀ (fun i => π₁ (u i)) := by
  apply Units.ext
  ext i j
  rw [abelPlaceMatrix_entry,diagonalMatrixUnits_val,diagonalMatrixUnits_val,
    Matrix.diagonal_apply,Matrix.diagonal_apply]
  split <;> first | rfl | exact map_zero _

private theorem abelSingleMatrix_eq {g : M} {x : H} (he : m x = g)
    (h : ∀ j : Place F, j ≠ v → abelPlaceMatrix F j x = 1) : i₀ g = x := by
  apply ext_atPlace F G
  intro j
  by_cases hj : j = v
  · subst j
    rw [← he,abelSingleMatrix_place,atPlace_placePart]
  · change atPlace F G j (ofPlace F G v _) = _
    rw [atPlace_ofPlace_of_ne F G v j hj]
    apply (localGLHomeomorph F 2 j).injective
    rw [map_one]
    exact (h j hj).symm

private def addAt : (j : Place F) → placeCompletion F j →+ Adeles F
  | .inl w => infiniteAdditiveInclusion F w
  | .inr w => finiteAdditiveInclusion F w

/-- The idèle of a local unit with other coordinates equal to one. -/
def abelPlaceIdele : (j : Place F) → (placeCompletion F j)ˣ →ₜ* Ideles F
  | .inl w => infiniteIdeleInclusion F w
  | .inr w => finiteIdeleInclusion F w

private theorem projection_other {j : Place F} (hj : j ≠ v) (a : R) (u : (R)ˣ) :
    adeleProjection F j (addAt F v a) = 0 ∧ adeleProjection F j (abelPlaceIdele F v u).val = 1 := by
  cases v with
  | inl w =>
    cases j with
    | inl y =>
      have hn : y ≠ w := fun he => hj (congrArg Sum.inl he)
      exact ⟨Pi.single_eq_of_ne hn a,Pi.mulSingle_eq_of_ne hn u.val⟩
    | inr y => exact ⟨rfl,rfl⟩
  | inr w =>
    cases j with
    | inr y =>
      have hn : y ≠ w := fun he => hj (congrArg Sum.inr he)
      exact ⟨Pi.single_eq_of_ne hn a,Pi.mulSingle_eq_of_ne hn u.val⟩
    | inl y => exact ⟨rfl,rfl⟩

private theorem abelSingleMatrix_shear (t : R) : i₀ (splitShear t) = (e).symm (splitShear (addAt F v t)) := by
  apply abelSingleMatrix_eq
  · rw [abelPlaceMatrix_shear]
    congr 1
    cases v with
    | inl w => exact infiniteProjection_infiniteAdditiveInclusion F w t
    | inr w => exact finiteProjection_finiteAdditiveInclusion F w t
  · intro j hj
    rw [abelPlaceMatrix_shear,(projection_other F v hj t 1).1]
    apply Units.ext
    ext i k
    fin_cases i <;> fin_cases k <;> simp [splitShear]

private theorem abelSingleMatrix_diagonal (u : Fin 2 → (R)ˣ) :
    i₀ (δ₀ u) = (e).symm (δ (fun i => abelPlaceIdele F v (u i))) := by
  apply abelSingleMatrix_eq
  · rw [abelPlaceMatrix_diagonal]
    congr 1
    funext i
    cases v with
    | inl w => exact infiniteIdeleProjection_inclusion F w (u i)
    | inr w => exact finiteIdeleProjection_inclusion F w (u i)
  · intro j hj
    rw [abelPlaceMatrix_diagonal]
    apply Units.ext
    ext i k
    rw [diagonalMatrixUnits_val,Matrix.diagonal_apply,Units.val_one,Matrix.one_apply]
    split
    · exact (projection_other F v hj 0 (u i)).2
    · rfl

/-- Simple-root height evaluated on a single matrix over the completion. -/
def abelPlaceHeight (g : M) : ℝ := splitHeight F hK hρ (i₀ g)

local notation "Z" => abelPlaceHeight F hK hρ v

theorem abelPlaceHeight_matrix (x : H) : Z (m x) = z₀ v x := by
  rw [abelPlaceHeight,abelSingleMatrix_place]
  rfl

theorem continuous_abelPlaceHeight : Continuous (Z) :=
  (continuous_cutoffCoordinate hi hK hρ α₀ Y).comp (i₀).continuous

theorem abelPlaceHeight_shear (t : R) (g : M) : Z (splitShear t * g) = Z g := by
  rw [abelPlaceHeight,map_mul,abelSingleMatrix_shear,splitHeight_shear]
  rfl

/-- The logarithm of the normalized absolute value on the local units. -/
def abelPlaceLog (u : (R)ˣ) : ℝ := splitLog F (abelPlaceIdele F v u)

theorem continuous_abelPlaceLog : Continuous (abelPlaceLog F v) :=
  (continuous_splitLog F).comp (abelPlaceIdele F v).continuous

theorem abelPlaceLog_mul (x y : (R)ˣ) :
    abelPlaceLog F v (x * y) = abelPlaceLog F v x + abelPlaceLog F v y := by
  rw [abelPlaceLog,map_mul,splitLog_mul]
  rfl

theorem abelPlaceHeight_diagonal (u : Fin 2 → (R)ˣ) (g : M) :
    Z (δ₀ u * g) = (abelPlaceLog F v (u 0) - abelPlaceLog F v (u 1)) / 2 + Z g := by
  rw [abelPlaceHeight,map_mul,abelSingleMatrix_diagonal,cutoffCoordinate_diagonal]
  rfl

theorem abelPlaceLog_inv (u : (R)ˣ) : abelPlaceLog F v u⁻¹ = -abelPlaceLog F v u := by
  have h := abelPlaceLog_mul F v u⁻¹ u
  rw [inv_mul_cancel,show abelPlaceLog F v 1 = 0 by simp [abelPlaceLog, splitLog]] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem abelPlaceLog_neg (u : (R)ˣ) : abelPlaceLog F v (-u) = abelPlaceLog F v u := by
  have h := abelPlaceLog_mul F v (-u) (-u)
  rw [neg_mul_neg,abelPlaceLog_mul] at h
  linarith

theorem abelPlaceMatrix_swap : m (splitSwap F) = Langlands.GeneralLinear.permutation 2 (R) Fin.revPerm := by
  apply Units.ext
  ext i j
  rw [splitSwap,abelPlaceMatrix_entry,AdelicGL.rational_apply,
    Langlands.GeneralLinear.permutation_entry,Langlands.GeneralLinear.permutation_entry]
  split <;> simp

end Langlands.KazhdanPatterson.RankTwoMoments
