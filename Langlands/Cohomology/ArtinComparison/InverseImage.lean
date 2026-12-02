import Langlands.Cohomology.ArtinComparison.ComplexEtaleSite
import Langlands.Topology.LocalHomeomorphOpens
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Topology.Sheaves.Sheaf

/-! # Classical inverse image of an étale module sheaf -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace Langlands.Cohomology.ArtinComparison

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom]

/-- The classical site functor restricted to the essentially small affine étale site. -/
abbrev affineClassicalSiteMap : X.left.AffineEtale ⥤
    TopCat.LocalHomeomorphOver (complexPoints X) :=
  Scheme.AffineEtale.Spec X.left ⋙ classicalSiteMap X

instance : (affineClassicalSiteMap X).IsContinuous (Scheme.AffineEtale.topology X.left)
    (TopCat.LocalHomeomorphOver.topology (complexPoints X)) :=
  Functor.isContinuous_comp _ _ _ X.left.smallEtaleTopology _

variable (R : Type) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{0} R
set_option hygiene false in
local notation "J" => X.left.smallEtaleTopology
set_option hygiene false in
local notation "Jaff" => Scheme.AffineEtale.topology X.left
set_option hygiene false in
local notation "Jlh" => TopCat.LocalHomeomorphOver.topology (complexPoints X)
set_option hygiene false in
local notation "Jopen" => Opens.grothendieckTopology (complexPoints X)
set_option hygiene false in
local notation "sol" => TopCat.LocalHomeomorphOver.opensSheafEquiv (complexPoints X) Mod
set_option hygiene false in
local notation "saf" => Scheme.AffineEtale.sheafEquiv X.left Mod

private instance : HasSheafify Jlh Mod :=
  Functor.IsDenseSubsite.hasSheafify_of_isEquivalence Jopen Jlh
    (TopCat.LocalHomeomorphOver.opensInclusion (complexPoints X))

private instance (F : X.left.AffineEtaleᵒᵖ ⥤ Mod) :
    (affineClassicalSiteMap X).op.HasPointwiseLeftKanExtension F := by
  intro U
  have : HasColimitsOfShape (CostructuredArrow (affineClassicalSiteMap X).op U) Mod :=
    HasColimitsOfShape.of_essentiallySmall.{0, 0} _ _
  infer_instance

/-- Direct image to the small étale site via the classical site functor. -/
def directImage : TopCat.Sheaf Mod (complexPoints X) ⥤ Sheaf J Mod :=
  (sol).functor ⋙ (classicalSiteMap X).sheafPushforwardContinuous Mod J Jlh

private def affineInverseImage : Sheaf Jaff Mod ⥤ Sheaf Jlh Mod :=
  Functor.sheafPullbackConstruction.sheafPullback (affineClassicalSiteMap X) Mod Jaff Jlh

/-- The analytification functor, formed by affine restriction, Kan extension and sheafification. -/
def inverseImage : Sheaf J Mod ⥤ TopCat.Sheaf Mod (complexPoints X) :=
  ((saf).inverse ⋙ affineInverseImage X R) ⋙ (sol).inverse

private def directImageFromAffineIso :
    (affineClassicalSiteMap X).sheafPushforwardContinuous Mod Jaff Jlh ⋙ (saf).functor ≅
      (classicalSiteMap X).sheafPushforwardContinuous Mod J Jlh :=
  Functor.associator ((classicalSiteMap X).sheafPushforwardContinuous Mod J Jlh)
    (saf).inverse (saf).functor ≪≫
  Functor.isoWhiskerLeft ((classicalSiteMap X).sheafPushforwardContinuous Mod J Jlh)
    (saf).counitIso ≪≫
  (((classicalSiteMap X).sheafPushforwardContinuous Mod J Jlh).rightUnitor)

/-- Inverse image is left adjoint to classical direct image. -/
def adjunction : inverseImage X R ⊣ directImage X R :=
  ((((saf).symm.toAdjunction).comp
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
      (affineClassicalSiteMap X) Mod Jaff Jlh)).ofNatIsoRight
        (directImageFromAffineIso X R)).comp (sol).symm.toAdjunction

instance : (inverseImage X R).IsLeftAdjoint := (adjunction X R).isLeftAdjoint
instance : (directImage X R).IsRightAdjoint := (adjunction X R).isRightAdjoint

end Langlands.Cohomology.ArtinComparison
