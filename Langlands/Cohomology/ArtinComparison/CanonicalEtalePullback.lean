import Langlands.Cohomology.ArtinComparison.CanonicalCohomologyNaturality
import Langlands.Geometry.EtaleGeometricCoefficientPullback

/-! # The canonical Artin map and geometric pullback with coefficients -/

noncomputable section

universe wX wY wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.EtaleDerivedSections
open Langlands.Geometry.EtaleDerivedGlobalPullback
open Langlands.Geometry.EtaleInverseImage (inverseImageIsoRestriction)
open Langlands.Cohomology.TopologicalDerivedSections (ordinaryCohomology cohomologyPullbackMap)

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

section EtaleObject

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (U : X.left.Etale)
  (R : Type) [CommRing R]

set_option hygiene false in
local notation "Y" => ((complexEtaleOver X).obj U).left
set_option hygiene false in
local notation "A" => (classicalSiteMap X).obj U
set_option hygiene false in
local notation "M" => ModuleCat.{0} R
set_option hygiene false in
local notation "B" => TopCat.LocalHomeomorphOver.restrictionIsoOrdinary (A).hom (A).prop R
set_option hygiene false in
local notation "P" => Langlands.Geometry.EtalePullback.restriction U.hom (M)

private instance : LocallyOfFiniteType (Y).hom :=
  inferInstanceAs (LocallyOfFiniteType (U.hom ≫ X.hom))

private def etaleObjectInverseImageIso :
    inverseImage X R ⋙ TopCat.Sheaf.pullback (M) (A).hom ≅
      Langlands.Geometry.EtaleInverseImage.inverseImage U.hom R ⋙ inverseImage Y R :=
  Functor.isoWhiskerLeft (inverseImage X R) (B).symm ≪≫
    inverseImageRestrictionIso X U R ≪≫
    Functor.isoWhiskerRight (inverseImageIsoRestriction U.hom R).symm (inverseImage Y R)

variable [HasDerivedCategory.{wX} (ModuleSheaf X.left R)]
  [derivedY : HasDerivedCategory.{wY} (ModuleSheaf (Y).left R)]
  [HasDerivedCategory.{wR} (M)]

set_option maxHeartbeats 850000 in
private theorem etaleObjectPullbackWithCoefficients (q : ℕ)
    {F : ModuleSheaf X.left R} {G : ModuleSheaf (Y).left R}
    (a : (Langlands.Geometry.EtaleInverseImage.inverseImage U.hom R).obj F ⟶ G) :
    cohomologyPullbackWithCoefficients.{0, wX, wY, wR} (X := X.left) (Z := (Y).left)
        U.hom R q a ≫
        (cohomologyComparison Y R q).app G =
      (cohomologyComparison X R q).app F ≫
        cohomologyPullbackMap R (A).hom q
          ((etaleObjectInverseImageIso X U R).hom.app F ≫ (inverseImage Y R).map a) := by
  let e := inverseImageIsoRestriction U.hom R
  let k := e.inv.app F ≫ a
  let H := (inverseImage X R).obj F
  let Φ := (inverseImageRestrictionIso X U R).hom.app F
  let Γ := ordinaryCohomology (complexPoints Y) R q
  let γ := cohomologyComparison Y R q
  have ha : e.hom.app F ≫ k = a := Iso.hom_inv_id_app_assoc e F a
  let pb := cohomologyPullbackWithCoefficients.{0, wX, wY, wR}
    (X := X.left) (Z := (Y).left) U.hom R q (F := F) (G := G)
  have hres : pb a =
      Langlands.Geometry.EtalePullback.cohomologyMapWithCoefficients U.hom R q k :=
    (congrArg pb ha).symm.trans
      (cohomologyPullbackWithCoefficients_restriction
        (X := X.left) (Z := (Y).left) U.hom R q k)
  have hn : (cohomology (Y).left R q).map k ≫ γ.app G =
      γ.app ((P).obj F) ≫ Γ.map ((inverseImage Y R).map k) := γ.naturality k
  have hc : (etaleObjectInverseImageIso X U R).hom.app F ≫ (inverseImage Y R).map a =
      (B).inv.app H ≫ Φ ≫ (inverseImage Y R).map k := by
    change ((B).inv.app H ≫ Φ ≫ (inverseImage Y R).map (e.inv.app F)) ≫
      (inverseImage Y R).map a =
        (B).inv.app H ≫ Φ ≫ (inverseImage Y R).map (e.inv.app F ≫ a)
    rw [(inverseImage Y R).map_comp]
    simp only [Category.assoc]
  change pb a ≫ γ.app G = _
  rw [hres, hc, Langlands.Geometry.EtalePullback.cohomologyMapWithCoefficients, Category.assoc]
  change (Langlands.Geometry.EtalePullback.cohomologyMap U.hom R q).app F ≫
    (cohomology (Y).left R q).map k ≫ γ.app G = _
  rw [hn, ← Category.assoc ((Langlands.Geometry.EtalePullback.cohomologyMap U.hom R q).app F),
    cohomologyComparison_restriction]
  let t := (TopologicalDerivedSections.cohomologyPullback R (A).hom q).app H
  let η := (cohomologyComparison X R q).app F
  change (η ≫ (t ≫ Γ.map ((B).inv.app H)) ≫ Γ.map Φ) ≫ Γ.map ((inverseImage Y R).map k) =
    η ≫ t ≫ Γ.map ((B).inv.app H ≫ Φ ≫ (inverseImage Y R).map k)
  rw [Γ.map_comp, Γ.map_comp]
  simp only [Category.assoc]

end EtaleObject

local notation "CP" => schemePointTopCatFunctor ℂ ℂ

private def inverseImageIsoOfStructureMap (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom]
    {Z : Scheme} (g : Z ⟶ X.left) [Etale g] (z : Z ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType (Over.mk z).hom] (hz : g ≫ X.hom = z) (R : Type) [CommRing R] :
    inverseImage X R ⋙ TopCat.Sheaf.pullback (ModuleCat.{0} R)
        ((CP).map (Over.homMk g hz : Over.mk z ⟶ X)) ≅
      Langlands.Geometry.EtaleInverseImage.inverseImage g R ⋙ inverseImage (Over.mk z) R := by
  subst z
  let U : X.left.Etale := MorphismProperty.Over.mk ⊤ g (inferInstance : Etale g)
  exact etaleObjectInverseImageIso X U R

variable {X Y : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
  (f : Y ⟶ X) [hf : Etale f.left] (R : Type) [CommRing R]

/-- Ordinary inverse image along the complex point map of an étale morphism
commutes with classical inverse image of the geometric étale coefficients. -/
def classicalEtalePullbackIso :
    inverseImage X R ⋙ TopCat.Sheaf.pullback (ModuleCat.{0} R) ((CP).map f) ≅
      Langlands.Geometry.EtaleInverseImage.inverseImage f.left R ⋙ inverseImage Y R := by
  letI : LocallyOfFiniteType (Over.mk Y.hom).hom := inferInstanceAs (LocallyOfFiniteType Y.hom)
  exact inverseImageIsoOfStructureMap X f.left Y.hom (Over.w f) R

variable [HasDerivedCategory.{wX} (ModuleSheaf X.left R)]
  [hY : HasDerivedCategory.{wY} (ModuleSheaf Y.left R)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} R)]

set_option maxHeartbeats 850000 in
/-- The canonical Artin map commutes with the geometric and ordinary
cohomology pullbacks along an étale morphism with a map of coefficients. -/
theorem cohomologyComparison_etalePullbackWithCoefficients (q : ℕ)
    {F : ModuleSheaf X.left R} {G : ModuleSheaf Y.left R}
    (a : (Langlands.Geometry.EtaleInverseImage.inverseImage f.left R).obj F ⟶ G) :
    cohomologyPullbackWithCoefficients.{0, wX, wY, wR} f.left R q a ≫
        (cohomologyComparison Y R q).app G =
      (cohomologyComparison X R q).app F ≫
        cohomologyPullbackMap R ((CP).map f) q
          ((classicalEtalePullbackIso f R).hom.app F ≫ (inverseImage Y R).map a) := by
  obtain ⟨Z, z, rfl⟩ := Over.mk_surjective Y
  obtain ⟨g, hg, rfl⟩ := Over.homMk_surjective f
  change (Z ⟶ X.left) at g
  change g ≫ X.hom = z at hg
  subst z
  let U : X.left.Etale := MorphismProperty.Over.mk ⊤ g (show Etale g from hf)
  exact etaleObjectPullbackWithCoefficients X U R (derivedY := hY) q a

end Langlands.Cohomology.ArtinComparison
