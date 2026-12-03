import Langlands.Cohomology.ArtinComparison.InverseImageTorsorProduct
import Langlands.Shimura.Coefficients.SiteInverseImageAssociated
import Langlands.Shimura.Coefficients.VaryingCoverInverse

/-! # Classical inverse image of the associated sheaf of a finite geometric torsor -/

noncomputable section

universe uI vI

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Shimura.Coefficients

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (R : Type) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{0} R
set_option hygiene false in
local notation "J" => X.left.smallEtaleTopology
set_option hygiene false in
local notation "S" => TopCat.LocalHomeomorphOver.topology (complexPoints X)
set_option hygiene false in
local notation "A" => classicalSiteMap X
set_option hygiene false in
local notation "Eopen" => TopCat.LocalHomeomorphOver.opensSheafEquiv (complexPoints X) Mod
set_option hygiene false in
local notation "L" => inverseImage X R ⋙ (Eopen).functor
set_option hygiene false in
local notation "adj" => inverseImageLocalHomeomorphAdjunction X R
set_option hygiene false in
local notation "ht" => terminalIsTerminal (C := X.left.Etale)
set_option hygiene false in
local notation "hAt" => (ht).isTerminalObj A

private instance : HasSheafify S Mod :=
  Functor.IsDenseSubsite.hasSheafify_of_isEquivalence (Opens.grothendieckTopology (complexPoints X)) S
    (TopCat.LocalHomeomorphOver.opensInclusion (complexPoints X))

private instance : PreservesFiniteLimits L :=
  inverseImageLocalHomeomorph_preservesFiniteLimits X R

section OneCover

variable {G : Type} [Group G] (Y : Action X.left.Etale G)

/-- The classical inverse image of the actual associated sheaf is the associated sheaf of
its image under the classical site functor. -/
def inverseImageAssociatedIso (hY : IsFiniteGeometricTorsor X.left Y) :
    etaleAssociatedFunctor (R := R) X.left Y ⋙ L ≅
      constantAssociatedFunctor S (((A).mapAction G).obj Y) := by
  have : Finite G := hY.1
  let β := SiteInverseImage.inverseImageConstantAssociatedMap A R adj Y ht hAt
  have : ∀ M, IsIso (β.app M) := fun M => by
    have : IsIso (SiteInverseImage.inverseImageProductMap A R adj Y.V
        ((constantSheaf J Mod).obj M.V)) :=
      isIso_inverseImageProductMap X R Y hY _
    exact SiteInverseImage.isIso_inverseImageConstantAssociatedMap_app A R adj Y ht hAt M
  have : IsIso β := NatIso.isIso_of_isIso_app β
  exact asIso β

@[simp] theorem inverseImageAssociatedIso_hom (hY : IsFiniteGeometricTorsor X.left Y) :
    (inverseImageAssociatedIso X R Y hY).hom =
      SiteInverseImage.inverseImageConstantAssociatedMap A R adj Y ht hAt := rfl

end OneCover

section Diagram

variable {I : Type uI} [Category.{vI} I] {D : I ⥤ GrpCat.{0}}
  (Y : EquivariantDiagram D X.left.Etale)
  (hY : ∀ i, IsFiniteGeometricTorsor X.left (Y.action i))
  (M : EquivariantDiagram D Mod)

set_option hygiene false in
local notation "Y'" i => ((A).mapAction (D.obj i)).obj (Y.action i)
set_option hygiene false in
local notation "etaleSystem" => etaleAssociatedVaryingSystem X.left Y hY M
set_option hygiene false in
local notation "e" i => (inverseImageAssociatedIso X R (Y.action i) (hY i)).app (M.action i)
set_option hygiene false in
local notation "eTarget(" i "," j "," f ")" => (inverseImageAssociatedIso X R (Y.action i) (hY i)).app
  ((Action.res Mod (D.map f).hom).obj (M.action j))

/-- The contravariant cover comparison on the classical site. -/
def classicalAssociatedCoverComparison {i j : I} (f : i ⟶ j) :
    (constantAssociatedFunctor S (Y' j)).obj (M.action j) ⟶
      (constantAssociatedFunctor S (Y' i)).obj ((Action.res Mod (D.map f).hom).obj (M.action j)) :=
  constantCrossCoverMap S (D.map f).hom (((A).mapAction (D.obj i)).map (Y.transition f))
    (𝟙 ((Action.res Mod (D.map f).hom).obj (M.action j)))

/-- The classical sheaf comparison commutes with the cover leg of each transition. -/
@[reassoc] theorem inverseImageAssociatedIso_coverComparison {i j : I} (f : i ⟶ j) :
    (L).map ((etaleAssociatedComparison X.left Y f).app M) ≫ (eTarget(i,j,f)).hom =
      (e j).hom ≫ classicalAssociatedCoverComparison X R Y M f := by
  change (L).map (constantCrossCoverMap J (D.map f).hom (Y.transition f)
      (𝟙 ((Action.res Mod (D.map f).hom).obj (M.action j)))) ≫ (eTarget(i,j,f)).hom = _
  exact SiteInverseImage.inverseImageConstantAssociatedMap_crossCover A R adj (Y.action j)
    ht hAt (D.map f).hom (Y.transition f) (𝟙 ((Action.res Mod (D.map f).hom).obj (M.action j)))

include hY in
/-- The classical cover comparison is invertible, as is the corresponding étale comparison. -/
theorem isIso_classicalAssociatedCoverComparison {i j : I} (f : i ⟶ j) :
    IsIso (classicalAssociatedCoverComparison X R Y M f) := by
  have : IsIso ((etaleAssociatedComparison X.left Y f).app M) :=
    etaleAssociatedComparison_app_isIso X.left Y hY f M
  have : IsIso ((e j).hom ≫ classicalAssociatedCoverComparison X R Y M f) := by
    rw [← inverseImageAssociatedIso_coverComparison X R Y hY M f]
    infer_instance
  exact IsIso.of_isIso_comp_left (e j).hom _

/-- The classical sheaf comparison commutes with the coefficient leg of each transition. -/
@[reassoc] theorem inverseImageAssociatedIso_reduction {i j : I} (f : i ⟶ j) :
    (L).map ((etaleAssociatedReduction X.left Y f).app M) ≫ (eTarget(i,j,f)).hom =
      (e i).hom ≫ (constantAssociatedFunctor S (Y' i)).map (M.transition f) :=
  (inverseImageAssociatedIso X R (Y.action i) (hY i)).hom.naturality (M.transition f)

/-- The associated system of classical coefficient sheaves and their reduction maps. -/
def classicalAssociatedSystem : I ⥤ Sheaf S Mod where
  obj i := (constantAssociatedFunctor S (Y' i)).obj (M.action i)
  map {i j} f := (e i).inv ≫ (L).map ((etaleSystem).map f) ≫ (e j).hom
  map_id i := by
    change (e i).inv ≫ (L).map ((etaleSystem).map (𝟙 i)) ≫ (e i).hom = _
    rw [(etaleSystem).map_id]
    erw [(L).map_id, Category.id_comp, Iso.inv_hom_id]
  map_comp f g := by simp only [CategoryTheory.Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- Each classical transition is coefficient reduction followed by the inverse of the
classical cover comparison. -/
@[reassoc] theorem classicalAssociatedSystem_map_comparison {i j : I} (f : i ⟶ j) :
    (classicalAssociatedSystem X R Y hY M).map f ≫
        classicalAssociatedCoverComparison X R Y M f =
      (constantAssociatedFunctor S (Y' i)).map (M.transition f) := by
  change ((e i).inv ≫ (L).map ((etaleSystem).map f) ≫ (e j).hom) ≫ _ = _
  simp only [Category.assoc]
  rw [← inverseImageAssociatedIso_coverComparison X R Y hY M f,
    ← CategoryTheory.Functor.map_comp_assoc]
  erw [etaleAssociatedTransition_comparison X.left Y hY f M,
    inverseImageAssociatedIso_reduction X R Y hY M f,
    Iso.inv_hom_id_assoc]

/-- The classical inverse-image comparison respects every transition of the original system. -/
def inverseImageAssociatedSystemIso : etaleSystem ⋙ L ≅ classicalAssociatedSystem X R Y hY M :=
  NatIso.ofComponents (fun i => e i) (by
    intro i j f
    change (L).map ((etaleSystem).map f) ≫ (e j).hom =
      (e i).hom ≫ (e i).inv ≫ (L).map ((etaleSystem).map f) ≫ (e j).hom
    rw [Iso.hom_inv_id_assoc])

end Diagram

end Langlands.Cohomology.ArtinComparison
