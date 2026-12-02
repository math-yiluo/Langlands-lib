import Langlands.Cohomology.EtaleFiniteness.ModuleSheafLift
import Langlands.Geometry.EtaleInverseImage
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Defs
import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# The underlying abelian sheaf of an inverse image

For a morphism of schemes `g : Z ⟶ Y`, a commutative ring `R` and a sheaf `T` of `R`-modules on
the small étale site of `Y`, the underlying abelian sheaf (values lifted to `AddCommGrpCat.{u + 1}`)
of the Library's inverse image `inverseImage g R T` is the weil-conjectures pullback
`Etale.upperStar` of the underlying abelian sheaf of `T`.
-/

noncomputable section

universe u

namespace Langlands.Cohomology

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.Geometry Langlands.Geometry.EtaleInverseImage

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace ModuleLiftInverseImage

variable {Y Z : Scheme.{u}} (g : Z ⟶ Y)

/-- Restriction of abelian sheaves from the small étale site to the small affine étale site. -/
abbrev affineRestriction :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤
      Sheaf (Scheme.AffineEtale.topology Y) AddCommGrpCat.{u + 1} :=
  (Scheme.AffineEtale.Spec Y).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
    (Scheme.AffineEtale.topology Y) Y.smallEtaleTopology

instance hasColimitsOfShape_costructuredArrow (V : Z.Etaleᵒᵖ) :
    HasColimitsOfShape (CostructuredArrow (affineSiteMap g).op V) AddCommGrpCat.{u + 1} :=
  HasColimitsOfShape.of_essentiallySmall.{u, u} AddCommGrpCat.{u + 1}
    (CostructuredArrow (affineSiteMap g).op V)

instance hasPointwiseLeftKanExtension_abelian
    (F : Y.AffineEtaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    (affineSiteMap g).op.HasPointwiseLeftKanExtension F := fun _ ↦ inferInstance

/-- The abelian analogue of the Library's inverse image: restrict to the affine étale site, take
the left Kan extension along `affineSiteMap g`, and sheafify. -/
def abelianInverseImage :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤
      Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  affineRestriction (Y := Y) ⋙
    Functor.sheafPullbackConstruction.sheafPullback (affineSiteMap g) AddCommGrpCat.{u + 1}
      (Scheme.AffineEtale.topology Y) Z.smallEtaleTopology

/-- `abelianInverseImage g` is left adjoint to the direct image `Etale.lowerStar`. -/
def abelianInverseImageAdjunction :
    abelianInverseImage g ⊣ Etale.lowerStar AddCommGrpCat.{u + 1} g :=
  (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (affineSiteMap g)
    AddCommGrpCat.{u + 1} (Scheme.AffineEtale.topology Y) Z.smallEtaleTopology).restrictFullyFaithful
    (Functor.FullyFaithful.ofFullyFaithful (affineRestriction (Y := Y)))
    (Functor.FullyFaithful.id _) (Functor.rightUnitor _).symm (Iso.refl _)

/-- The weil-conjectures pullback is the abelian analogue of the Library's inverse image. -/
def upperStarIsoAbelianInverseImage :
    Etale.upperStar AddCommGrpCat.{u + 1} g ≅ abelianInverseImage g :=
  (Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).leftAdjointUniq
    (abelianInverseImageAdjunction g)

variable (R : Type u) [CommRing R]

instance moduleLiftFunctor_preservesColimit (V : Z.Etaleᵒᵖ)
    (P : Y.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} R) :
    PreservesColimit (CostructuredArrow.proj (affineSiteMap g).op V ⋙ P)
      (moduleLiftFunctor R) := by
  have : HasColimitsOfShape (CostructuredArrow (affineSiteMap g).op V) AddCommGrpCat.{u} :=
    HasColimitsOfShape.of_essentiallySmall.{u, u} AddCommGrpCat.{u}
      (CostructuredArrow (affineSiteMap g).op V)
  infer_instance

/-- The underlying abelian presheaf of a left Kan extension along `affineSiteMap g` is the left
Kan extension of the underlying abelian presheaf. -/
def leftKanExtensionModuleLiftIso (P : Y.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} R) :
    (affineSiteMap g).op.leftKanExtension P ⋙ moduleLiftFunctor R ≅
      (affineSiteMap g).op.leftKanExtension (P ⋙ moduleLiftFunctor R) :=
  Functor.leftKanExtensionCompIsoOfPreserves (moduleLiftFunctor R) P (affineSiteMap g).op

end ModuleLiftInverseImage

open ModuleLiftInverseImage

variable {Y Z : Scheme.{u}} (g : Z ⟶ Y) {R : Type u} [CommRing R]

/-- **The underlying abelian sheaf of an inverse image.** For an arbitrary morphism of schemes
`g : Z ⟶ Y` and a sheaf `T` of `R`-modules on the small étale site of `Y`, the underlying abelian
sheaf of the inverse image `g^* T`, with values lifted to `AddCommGrpCat.{u + 1}`, is the
pullback `Etale.upperStar` along `g` of the underlying abelian sheaf of `T`. -/
def moduleLiftInverseImageIso (T : Sheaf Y.smallEtaleTopology (ModuleCat.{u} R)) :
    moduleLiftSheaf ((inverseImage g R).obj T) ≅
      (Etale.upperStar AddCommGrpCat.{u + 1} g).obj (moduleLiftSheaf T) :=
  ((sheafComposeNatIso Z.smallEtaleTopology (moduleLiftFunctor R)
      (sheafificationAdjunction Z.smallEtaleTopology (ModuleCat.{u} R))
      (sheafificationAdjunction Z.smallEtaleTopology AddCommGrpCat.{u + 1})).app
        ((affineSiteMap g).op.leftKanExtension
          ((Scheme.AffineEtale.Spec Y).op ⋙ T.obj))).symm ≪≫
    (presheafToSheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}).mapIso
      (leftKanExtensionModuleLiftIso g R ((Scheme.AffineEtale.Spec Y).op ⋙ T.obj)) ≪≫
    ((upperStarIsoAbelianInverseImage g).app (moduleLiftSheaf T)).symm

end Langlands.Cohomology
