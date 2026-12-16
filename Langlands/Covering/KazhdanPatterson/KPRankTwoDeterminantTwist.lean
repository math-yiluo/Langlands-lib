import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelWeylSupport
import Langlands.Global.AdelicAdjunctionIwasawaMeasure
import Langlands.Global.AdelicGLBorelBandCover
import Langlands.Global.AdelicSiegelNormOne
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.GeneralLinearStandardFamily
  Langlands.Global.GeneralLinearGroupPoints Langlands.Global.AdelicBlockEisensteinGeometry
  Langlands.Global.AdelicBlockDeterminantCharacter Langlands.GeneralLinear.BlockShape

variable (F : Type) [Field F] [NumberField F]
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin 2) 𝕜
local notation "B" => singletons 2
local notation "J" => GeneralLinearStandardFamily.blockIndex F 2 B
local notation "P" => StandardParabolicFamily.P (family F 2) J
local notation "M" => StandardParabolicFamily.M (family F 2) J
local notation "p" => StandardParabolicFamily.p (family F 2) J
local notation "l" => StandardParabolicFamily.l (family F 2) J
private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := smoothStatement (Fin 2) 𝕜
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic.GroupSchemeFunctions
set_option quotPrecheck false
local notation "W" => (Over.mk (𝟙 (Spec 𝕜)) ⟶ (G).X)
local notation "D" => AdelicGroupPoints F M
local notation "Pair" => Fin 2 → Ideles F
local notation "ι" => diagonalLevi F
local notation "H" => AdelicGroupPoints F G

/-- The full idèle determinant on the ordinary adelic group scheme points. -/
def ordinaryDeterminant : H →ₜ* Ideles F :=
  (AdelicGL.determinant F 2).comp (ContinuousMonoidHom.toContinuousMonoidHom (adelicHomeomorph F 2))

theorem ordinaryDeterminant_rational (g : RationalGroupPoints F G) :
    ordinaryDeterminant F (rational F G g) =
      diagonalUnits F (Matrix.GeneralLinearGroup.det (rationalEquiv F 2 g)) := by
  change AdelicGL.determinant F 2 (adelicHomeomorph F 2 (rational F G g)) = _
  rw [adelicHomeomorph_rational]
  exact Matrix.GeneralLinearGroup.map_det (algebraMap F (Adeles F)) (rationalEquiv F 2 g)

omit [NumberField F] in
private theorem determinant_eval (R : CommAlgCat 𝕜) (x : (G).affinePoints R) :
    characterUnits F G (determinantCharacter (Fin 2) 𝕜).toMul R x =
      Matrix.GeneralLinearGroup.det (affinePointsEquiv (Fin 2) 𝕜 R x) := by
  let e := affinePointsEquiv (Fin 2) 𝕜 R
  have hx := characterOnAffineMatrices_apply (determinantCharacter (Fin 2) 𝕜).toMul R (e x)
  rw [MulEquiv.symm_apply_apply] at hx
  exact hx.symm.trans (characterOnAffineMatrices_determinantCharacter (n := Fin 2) R (e x))

theorem ordinaryDeterminant_unipotent {V : GroupScheme (Spec (CommRingCat.of F))}
    (hV : IsUnipotent V) (j : V ⟶ G) (u : AdelicGroupPoints F V) :
    ordinaryDeterminant F (map F V G j u) = 1 := by
  let R := CommAlgCat.of F (Adeles F)
  let d := (determinantCharacter (Fin 2) 𝕜).toMul
  have h : characterUnits F V (j ≫ d) R u = 1 := by
    rw [charactersTrivialAlong_of_isUnipotent F V G j hV d, characterUnits_one]
  rw [characterUnits_comp] at h
  exact (determinant_eval F R (map F V G j u)).symm.trans h

theorem continuous_diagonalLevi : Continuous (diagonalLevi F) := by
  have : IsClosedImmersion (l ≫ p).hom.hom.left :=
    ((family F 2).isCompatible J).levi.isClosedSubgroup.comp
      ((family F 2).isCompatible J).parabolic.isClosedSubgroup
  apply (isClosedEmbedding_map F M G (l ≫ p)).isEmbedding.continuous_iff.mpr
  apply (adelicHomeomorph F 2).isHomeomorph.isEmbedding.continuous_iff.mpr
  convert (PrimitiveAdelicHeight.continuous_borelDiagonal F 2).subtype_val using 1
  funext z
  apply Units.ext
  simp only [Function.comp_apply, map_comp_apply_of_hom]
  exact diagonalLevi_matrix F z

theorem diagonalLevi_rational (x : Fin 2 → Fˣ) :
    ι (fun i => diagonalUnits F (x i)) ∈ AdelicGroupPoints.rationalSubgroup F M := by
  have : IsClosedImmersion (l ≫ p).hom.hom.left :=
    ((family F 2).isCompatible J).levi.isClosedSubgroup.comp
      ((family F 2).isCompatible J).parabolic.isClosedSubgroup
  apply ParabolicIwasawaMeasure.mem_rationalSubgroup_of_map (l ≫ p)
  refine ⟨(rationalEquiv F 2).symm (diagonalMatrixUnits F x), ?_⟩
  apply (adelicHomeomorph F 2).injective
  change _ = adelicHomeomorph F 2 (map F M G (l ≫ p) (ι (fun i => diagonalUnits F (x i))))
  rw [adelicHomeomorph_rational, MulEquiv.apply_symm_apply, map_comp_apply_of_hom]
  apply Units.ext
  rw [diagonalLevi_matrix]
  ext i j
  change algebraMap F (Adeles F) (Matrix.diagonal (fun i => (x i : F)) i j) = _
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    rfl
  · simp [Matrix.diagonal_apply_ne _ h]

theorem ordinaryDeterminant_diagonal (a : Ideles F) :
    ordinaryDeterminant F (map F P G p (map F M P l (ι (Pi.mulSingle 0 a)))) = a := by
  apply Units.ext
  change (adelicHomeomorph F 2 (map F P G p (map F M P l (ι (Pi.mulSingle 0 a))))).val.det = _
  rw [diagonalLevi_matrix, Matrix.det_diagonal, Fin.prod_univ_two]
  simp

theorem determinant_character_properties {φ : H → ℂ} {χ : D →* ℂˣ} {ξ : Ideles F →* ℂˣ}
    (hχ : IsInducingCharacter p l φ χ)
    (h : ∀ m, χ m = ξ (ordinaryDeterminant F (map F P G p (map F M P l m)))) :
    Continuous (fun a => (ξ a : ℂ)) ∧ ∀ a, ξ (diagonalUnits F a) = 1 := by
  have hr (a : Ideles F) : ξ a = χ (ι (Pi.mulSingle 0 a)) := by
    rw [h, ordinaryDeterminant_diagonal]
  constructor
  · simp_rw [hr]
    exact hχ.1.comp ((continuous_diagonalLevi F).comp (continuous_mulSingle (A := fun _ : Fin 2 => Ideles F) 0))
  · intro a
    rw [hr]
    apply hχ.2.2.2.1
    convert diagonalLevi_rational F (Pi.mulSingle 0 a) using 2
    funext i
    fin_cases i <;> simp

end Langlands.KazhdanPatterson.RankTwoMoments
