import Langlands.Global.AdelicCharacterParameterPullback
import Langlands.Global.AdelicSquareIntegrableInducedForms
import Langlands.GroupScheme.Dynamic.AdjointDeterminantModelIndependence

/-! # Modulus parameters under group-scheme isomorphisms -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.GroupScheme.Lie

/-- The adjoint determinant character pulls back along an isomorphism of
affine finite-type groups. -/
theorem characterRestrict_adjointDeterminantCharacter_iso
    {F : Type u} [Field F] {H G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom] [IsAffine H.X.left] [IsAffine G.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType G.X.hom] (e : H ≅ G) :
    characterRestrict e.hom (adjointDeterminantCharacter G) = adjointDeterminantCharacter H := by
  apply AutomorphicAction.characterRestrict_determinantCharacter_of_intertwining
    (AutomorphicAction.conjugation (𝟙 H)) (AutomorphicAction.conjugation (𝟙 G)) e.hom e
    ?_ (finiteCoordinates H) (finiteCoordinates G)
  intro T h x
  simp only [AutomorphicAction.conjugation_act, Grp.id_hom_hom, Category.comp_id,
    MonObj.mul_comp, GrpObj.inv_comp]

end Langlands.GroupScheme.Lie

namespace Langlands.Global

open GroupScheme AdelicGroupPoints

/-- The modulus and half-modulus parameters are invariant under changing the
group-scheme model by an isomorphism. -/
def ModulusParameterIsomorphismStatement : Prop :=
  ∀ {F : Type} [Field F] {H G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom] [IsAffine H.X.left] [IsAffine G.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType G.X.hom] (e : H ≅ G),
    parameterRestrict e.hom (modulusParameter F G) = modulusParameter F H ∧
    parameterRestrict e.hom (halfModulusParameter F G) = halfModulusParameter F H

theorem modulusParameterIsomorphism : ModulusParameterIsomorphismStatement := by
  intro F _ H G _ _ _ _ _ _ e
  constructor <;>
    simp only [modulusParameter, halfModulusParameter, complexCharacterParameterPullback_tmul,
      Lie.characterRestrict_adjointDeterminantCharacter_iso e]

end Langlands.Global
