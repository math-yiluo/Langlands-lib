import Langlands.Cohomology.ArtinComparison.InverseImageLocalHomeomorph
import Langlands.Cohomology.ArtinComparison.TopologicalTorsor
import Langlands.Shimura.Coefficients.SiteInverseImageTorsorProduct
import Langlands.Shimura.Coefficients.TorsorSectionSplittingProof

/-! # Classical inverse image of sections over a finite geometric torsor -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Shimura.Coefficients

namespace Langlands.Cohomology.ArtinComparison

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (R : Type) [CommRing R]
  {G : Type} [Group G] (Y : Action X.left.Etale G)

set_option hygiene false in
local notation "Mod" => ModuleCat.{0} R
set_option hygiene false in
local notation "adj" => inverseImageLocalHomeomorphAdjunction X R
set_option hygiene false in
local notation "F" => classicalSiteMap X
set_option hygiene false in
local notation "S" => TopCat.LocalHomeomorphOver.topology (complexPoints X)

/-- The canonical product-sheaf morphism for classical inverse image is invertible for a
finite geometric torsor. -/
theorem isIso_inverseImageProductMap (hY : IsFiniteGeometricTorsor X.left Y)
    (H : Sheaf X.left.smallEtaleTopology Mod) :
    IsIso (SiteInverseImage.inverseImageProductMap F R adj Y.V H) := by
  have : Finite G := hY.1
  have : (forget Mod).IsCorepresentable :=
    (Langlands.Geometry.EtaleGodement.moduleForgetCorepresentable R).isCorepresentable
  have : (S).HasSheafCompose (forget Mod) := inferInstance
  let conservative := TopCat.LocalHomeomorphOver.isConservativeFamilyOfPoints (complexPoints X)
  apply ((conservative.jointlyReflectIsomorphisms Mod).isIso_iff _).mpr
  rintro ⟨_, ⟨x⟩⟩
  let p := TopCat.LocalHomeomorphOver.point x
  obtain ⟨y, hy⟩ := classicalAction_surjective X Y hY x
  let t := (TopCat.LocalHomeomorphOver.pointFiberEquiv x ((F).obj Y.V)).symm ⟨y, hy⟩
  exact SiteInverseImage.isIso_stalk_inverseImageProductMap F R adj Y p
    (classicalSiteMap_coverPreserving X) t (etaleTorsorSectionSplitting X.left G Y hY R)
    (topologicalTorsorSectionSplitting (((F).mapAction G).obj Y)
      (classicalAction_fibresSimplyTransitive X Y hY) R) H

end Langlands.Cohomology.ArtinComparison
