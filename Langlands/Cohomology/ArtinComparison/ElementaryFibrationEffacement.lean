import Langlands.Cohomology.ArtinComparison.ConstantEffacement
import Langlands.Cohomology.ArtinComparison.EtaleObjectEdgeSequence
import Langlands.Cohomology.ArtinComparison.TopologicalDirectImageEtaleSections

/-! # The two-row effacement step along a morphism of complex schemes -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Shimura.Coefficients (etaleObjectPullback)

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable (S X : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom] [LocallyOfFiniteType X.hom]
  (f : X ⟶ S) (R : Type) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{0} R
set_option hygiene false in
local notation "E" => etaleObjectPullback f.left
set_option hygiene false in
local notation "D" => TopCat.Sheaf.pushforward Mod ((schemePointTopCatFunctor ℂ ℂ).map f)

variable (F : TopologicalDerivedSections.ModuleSheaf (complexPoints X) R)

set_option hygiene false in
local notation "K" => ordinaryDirectImageResolution S X f R F

/-- If the ordinary higher direct images above degree one vanish and the two
cohomology rows are locally effaced over the base, then so are the cohomology
classes over the pulled-back étale objects. -/
theorem effacedAtComplexPoints_pullbackSections_of_twoRows (n : ℕ)
    (hvan : ∀ i, IsZero (((D).rightDerived (i + 2)).obj F))
    (h₀ : EffacedAtComplexPoints S R (derivedSectionsOnEtaleObjects S R ((K).homology 0) (n + 2)))
    (h₁ : EffacedAtComplexPoints S R (derivedSectionsOnEtaleObjects S R ((K).homology 1) (n + 1))) :
    EffacedAtComplexPoints S R ((E).op ⋙ derivedSectionsOnEtaleObjects X R F (n + 2)) := by
  let hinj := ordinaryDirectImageResolution_injective S X f R F
  have hex (i : ℕ) : (K).ExactAt (i + 2) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
      ((hvan i).of_iso ((injectiveResolution F).isoRightDerivedObj D (i + 2)).symm)
  let L := etaleObjectEdgeSequence S R K hinj hex n
  let e : L.X₂ ≅ (E).op ⋙ derivedSectionsOnEtaleObjects X R F (n + 2) :=
    NatIso.ofComponents
      (fun U => ordinaryDirectImageResolutionEvaluationIso S X f R F (n + 2) U.unop)
      (fun a => ordinaryDirectImageResolutionEvaluationIso_spatial S X f R F (n + 2) a.unop)
  exact EffacedAtComplexPoints.of_iso S R
    (effacedAtComplexPoints_of_etaleObjectEdgeRows S R K hinj hex n h₀ h₁) e

omit [LocallyOfFiniteType S.hom] in
/-- Effacement on pulled-back étale objects of the base gives pointed local
effacement on the total space. -/
theorem constantLocalEffacementAt_of_effacedBase
    (M : Mod) (q : ℕ) (x : complexPoints X)
    (h : let C := (constantSheaf (Opens.grothendieckTopology (complexPoints X)) Mod).obj M
      EffacedAtComplexPoints S R ((E).op ⋙ derivedSectionsOnEtaleObjects X R C (q + 1))) :
    ConstantLocalEffacementAt X R M q x := by
  intro a
  let C := (constantSheaf (Opens.grothendieckTopology (complexPoints X)) Mod).obj M
  let I := identityEtaleObject S.left
  let I' := identityEtaleObject X.left
  let e : (E).obj I ≅ I' := MorphismProperty.Over.isoMk
    (asIso (pullback.snd (𝟙 S.left) f.left)) (by simp [I, I', identityEtaleObject])
  let y : complexPoints S := x ≫ f
  let u : (complexEtalePoint S y).fiber.obj I := Over.homMk y.left (Category.comp_id _)
  let b := (NatTrans.rightDerived (sectionsOnEtaleObjectMap X R e.hom) (q + 1)).app C a
  obtain ⟨V, g, v, _, hb⟩ := h y I u b
  have hv : v.left ≫ V.hom = x.left ≫ f.left := Over.w v
  let w := pullback.lift v.left x.left hv
  let z : (complexEtalePoint X x).fiber.obj ((E).obj V) :=
    Over.homMk w (pullback.lift_snd _ _ _)
  refine ⟨(E).obj V, (E).map g ≫ e.hom, z, ?_⟩
  rw [sectionsOnEtaleObjectMap_comp, NatTrans.rightDerived_comp, NatTrans.comp_app]
  exact hb

end Langlands.Cohomology.ArtinComparison
