import Langlands.Geometry.Analytic.CompletedGaloisEquivariantSiteContinuity
import Langlands.Geometry.Analytic.FixedFieldHausdorffTopology
import Langlands.Geometry.Analytic.EtaleOpenDomains.Proof
import Langlands.Geometry.Analytic.EtalePretopology
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv

/-! # Restriction of étale sheaves to Hausdorff étale test objects -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology
open Langlands.Analytic.CompatibleAtlasPresentation (localizedSaturationFunctor
  localizedSaturationEquivalence)
open Langlands.Analytic.SaturatedAtlasPresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w w'

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField

variable {K : CompleteUltrametricField.{u}}
  (X : (fixedFieldHausdorffProperty.{u, v} K).FullSubcategory)
  {Y : SaturatedAtlasPresentation.LocalizedCategory.{u, max u v, max u v} (K := K.carrier)}
  (i : (localizedSaturationFunctor (K := K.carrier)).obj X.obj ≅ Y)

/-- A Hausdorff étale test object over `X`, regarded through saturation as an
étale space over `Y`, where the saturation of `X` is identified with `Y` by `i`. -/
def fixedFieldHausdorffEtaleSaturation : FixedFieldHausdorffSite etale X ⥤ EtaleSite Y :=
  fixedFieldHausdorffSaturationOver X etale ⋙ (EtaleSite.translate i).functor

/-- Saturation keeps the underlying points of the test objects and their maps. -/
theorem fixedFieldHausdorffEtaleSaturation_points :
    fixedFieldHausdorffEtaleSaturation X i ⋙ EtaleSite.points Y =
      fixedFieldHausdorffPoints etale X := by
  change MorphismProperty.Over.forget _ ⊤ X ⋙ Over.forget X ⋙
      (fixedFieldHausdorffProperty K).ι ⋙
        ((localizedSaturationFunctor (K := K.carrier) :
            K.CompatibleAnalyticCategory.{u, v} ⥤ _) ⋙
          SaturatedAtlasPresentation.localizedSpaceFunctor) ⋙ forget TopCat = _
  rw [CompatibleAtlasPresentation.localizedSaturationFunctor_spaceFunctor]
  rfl

/-- The two formulations of the Hausdorff étale topology give the same site. -/
theorem fixedFieldHausdorffEtaleTopology_eq :
    fixedFieldHausdorffEtaleTopology X = fixedFieldHausdorffTopology etale X := by
  unfold fixedFieldHausdorffEtaleTopology fixedFieldHausdorffTopology
    fixedFieldHausdorffPrecoverage etalePrecoverage
  rw [← Precoverage.comap_comp]
  congr 2
  exact fixedFieldHausdorffEtaleSaturation_points X (Iso.refl _)

/-- Saturation sends jointly surjective families of Hausdorff étale test
objects to étale coverings. -/
theorem fixedFieldHausdorffEtaleSaturation_precoverage_le :
    fixedFieldHausdorffPrecoverage etale X ≤
      (etalePrecoverage Y).comap (fixedFieldHausdorffEtaleSaturation X i) := by
  have h : (etalePrecoverage Y).comap (fixedFieldHausdorffEtaleSaturation X i) =
      Types.jointlySurjectivePrecoverage.comap
        (fixedFieldHausdorffEtaleSaturation X i ⋙ EtaleSite.points Y) := by
    rw [etalePrecoverage, ← Precoverage.comap_comp]
  rw [h, fixedFieldHausdorffEtaleSaturation_points]
  exact le_rfl

/-- Every cospan of Hausdorff étale test objects has a commutative square over
it whose saturation is a pullback of étale spaces over `Y`. -/
theorem fixedFieldHausdorffEtaleSaturation_hasImagePullbacks :
    Langlands.Sheaf.HasImagePullbacks (fixedFieldHausdorffEtaleSaturation X i) := by
  intro U V W f g
  obtain ⟨P, p₁, p₂, hw, hpb⟩ := FixedFieldHausdorffSite.exists_etalePullback f g
  refine ⟨P, p₁, p₂, hw, ?_⟩
  let F : EtaleSite Y ⥤ SaturatedAtlasPresentation.LocalizedCategory.{u, max u v, max u v}
      (K := K.carrier) :=
    MorphismProperty.Over.forget _ ⊤ Y ⋙ Over.forget Y
  apply IsPullback.of_map_of_faithful F
  exact hpb.map (localizedSaturationFunctor (K := K.carrier))

/-- Saturation of Hausdorff étale test objects is continuous for the jointly
surjective topologies. -/
theorem fixedFieldHausdorffEtaleSaturation_isContinuous :
    (fixedFieldHausdorffEtaleSaturation X i).IsContinuous
      (fixedFieldHausdorffTopology etale X) (etaleTopology Y) :=
  (fixedFieldHausdorffEtaleSaturation_hasImagePullbacks X i).isContinuous _ _
    (fixedFieldHausdorffEtaleSaturation_precoverage_le X i)

variable (A : Type w) [Category.{w'} A]

/-- Restrict an étale sheaf on `Y` to the Hausdorff étale test objects over
`X`, through the identification `i` of the saturation of `X` with `Y`. -/
def fixedFieldHausdorffEtaleRestriction :
    Sheaf (etaleTopology Y) A ⥤ Sheaf (fixedFieldHausdorffTopology etale X) A :=
  letI := fixedFieldHausdorffEtaleSaturation_isContinuous X i
  (fixedFieldHausdorffEtaleSaturation X i).sheafPushforwardContinuous A
    (fixedFieldHausdorffTopology etale X) (etaleTopology Y)

section Density

local notation "F" => fixedFieldHausdorffEtaleSaturation X i
set_option hygiene false in
local notation "S" => (localizedSaturationFunctor (K := K.carrier) :
  CompleteUltrametricField.CompatibleAnalyticCategory.{u, v} K ⥤ _)

/-- Every triangle between saturated Hausdorff test objects uniquely lifts to
the compatible presentations. -/
def fixedFieldHausdorffEtaleSaturationFullyFaithful :
    (F).FullyFaithful where
  preimage {U V} f := by
    let g : U.left.obj ⟶ V.left.obj := (S).preimage f.left
    refine MorphismProperty.Over.homMk (ObjectProperty.homMk g) ?_
    apply ObjectProperty.hom_ext
    apply (S).map_injective
    apply (cancel_mono i.hom).mp
    change (S).map (g ≫ V.hom.hom) ≫ i.hom = (S).map U.hom.hom ≫ i.hom
    rw [Functor.map_comp, Category.assoc, Functor.map_preimage]
    exact MorphismProperty.Over.w f
  map_preimage f := by
    apply MorphismProperty.Over.Hom.ext
    change (S).map ((S).preimage f.left) = f.left
    exact (S).map_preimage f.left
  preimage_map f := by
    apply MorphismProperty.Over.Hom.ext
    apply ObjectProperty.hom_ext
    change (S).preimage ((S).map f.left.hom) = f.left.hom
    exact (S).preimage_map f.left.hom

instance : (F).Full := (fixedFieldHausdorffEtaleSaturationFullyFaithful X i).full
instance : (F).Faithful := (fixedFieldHausdorffEtaleSaturationFullyFaithful X i).faithful

/-- Each point of an étale test object lies in a Hausdorff open analytic
domain. Its compatible presentation gives a factorization through a
Hausdorff étale test object. -/
theorem fixedFieldHausdorffEtaleSaturation_isCoverDense : (F).IsCoverDense (etaleTopology Y) where
  is_cover U := by
    apply mem_etaleTopology_of_jointlySurjective
    intro x
    change (localizedSpaceFunctor.obj U.left : Type (max u v)) at x
    obtain ⟨N, hN, hNT₂⟩ := (presentationOf U.left).presentation.atlas.locallyHausdorff x
    let O := interior N
    have hO : IsOpen O := isOpen_interior
    have hx : x ∈ O := mem_interior_iff_mem_nhds.mpr hN
    have hOT₂ : T2Space O :=
      @Topology.IsEmbedding.t2Space _ _ _ _ hNT₂ _ (Topology.IsEmbedding.inclusion interior_subset)
    let D := (presentationOf U.left).openDomain O hO
    let W := domainObj U.left D
    let j := domainι U.left D
    have hj : etale j := etaleOpenDomainStatement U.left O hO
    let e := localizedSaturationEquivalence.{u, max u v} (K := K.carrier)
    let c : (S).obj (e.inverse.obj W) ≅ W := e.counitIso.app W
    let B : (fixedFieldHausdorffProperty.{u, v} K).FullSubcategory :=
      ⟨e.inverse.obj W, hausdorffCompatibleProperty_saturationInverse K W hOT₂⟩
    let g : B.obj ⟶ X.obj := (S).preimage ((c.hom ≫ j ≫ U.hom) ≫ i.inv)
    have hg : (S).map g ≫ i.hom = c.hom ≫ j ≫ U.hom := by
      rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hB : etale ((S).map g) := by
      apply (MorphismProperty.cancel_right_of_respectsIso etale ((S).map g) i.hom).mp
      rw [hg]
      exact etale_comp (etale_of_isIso c.hom) (etale_comp hj U.prop)
    let V : FixedFieldHausdorffSite etale X :=
      MorphismProperty.Over.mk ⊤ (ObjectProperty.homMk g : B ⟶ X) hB
    let a : (F).obj V ⟶ U := MorphismProperty.Over.homMk (c.hom ≫ j) (by
      rw [Category.assoc]
      exact hg.symm)
    refine ⟨(F).obj V, a, ⟨⟨V, 𝟙 _, a, Category.id_comp _⟩⟩, ?_⟩
    let xW : localizedSpaceFunctor.obj W := ⟨x, hx⟩
    refine ⟨localizedSpaceFunctor.map c.inv xW, ?_⟩
    change (localizedSpaceFunctor.map (c.hom ≫ j)) (localizedSpaceFunctor.map c.inv xW) = x
    rw [← TopCat.comp_app, ← Functor.map_comp, Iso.inv_hom_id_assoc]
    rfl

/-- Saturation exhibits the Hausdorff étale test objects as a dense subsite. -/
theorem fixedFieldHausdorffEtaleSaturation_isDenseSubsite :
    (F).IsDenseSubsite (fixedFieldHausdorffTopology etale X) (etaleTopology Y) where
  isCoverDense' := fixedFieldHausdorffEtaleSaturation_isCoverDense X i
  functorPushforward_mem_iff {U T} := by
    constructor
    · intro hT
      obtain ⟨R, hR, hRT⟩ :=
        (Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition
          (J := etalePrecoverage Y)).mp hT
      have hpts : T.arrows ∈ fixedFieldHausdorffPrecoverage etale X U := by
        unfold fixedFieldHausdorffPrecoverage
        rw [← fixedFieldHausdorffEtaleSaturation_points X i]
        rw [Presieve.mem_comap_jointlySurjectivePrecoverage_iff]
        intro x
        obtain ⟨W, f, hf, y, hy⟩ := (mem_etalePrecoverage_iff.mp hR) x
        obtain ⟨V, g, k, hg, rfl⟩ := hRT _ _ hf
        refine ⟨V, g, hg, (EtaleSite.points Y).map k y, ?_⟩
        exact (Functor.map_comp_apply (EtaleSite.points Y) k ((F).map g) y).symm.trans hy
      simpa [fixedFieldHausdorffTopology] using Precoverage.generate_mem_toGrothendieck hpts
    · exact (fixedFieldHausdorffEtaleSaturation_hasImagePullbacks X i).coverPreserving
        (fixedFieldHausdorffPrecoverage etale X) (etalePrecoverage Y)
          (fixedFieldHausdorffEtaleSaturation_precoverage_le X i) |>.cover_preserve

/-- Restriction to Hausdorff étale test objects is an equivalence whenever
the coefficient category has the limits for the right Kan extension. -/
def fixedFieldHausdorffEtaleSheafEquivalence
    [∀ U : (EtaleSite Y)ᵒᵖ, HasLimitsOfShape (StructuredArrow U (F).op) A] :
    Sheaf (etaleTopology Y) A ≌ Sheaf (fixedFieldHausdorffTopology etale X) A := by
  letI := fixedFieldHausdorffEtaleSaturation_isDenseSubsite X i
  haveI : (fixedFieldHausdorffEtaleRestriction X i A).IsEquivalence := by
    unfold fixedFieldHausdorffEtaleRestriction
    infer_instance
  exact (fixedFieldHausdorffEtaleRestriction X i A).asEquivalence

end Density

section SaturationInverse

variable {K : CompleteUltrametricField.{u}}
  (Y : SaturatedAtlasPresentation.LocalizedCategory.{u, max u v, max u v} (K := K.carrier))
  (hY : fixedFieldHausdorffProperty.{u, v} K
    ((CompatibleAtlasPresentation.localizedSaturationEquivalence (K := K.carrier)).inverse.obj Y))
  (A : Type w) [Category.{w'} A]

/-- Restrict an étale sheaf on `Y` to the Hausdorff étale test objects over the
compatible analytic space whose saturation is `Y`, identified with `Y` by the
counit of the saturation equivalence. -/
def saturationInverseEtaleRestriction :
    Sheaf (etaleTopology Y) A ⥤ Sheaf (fixedFieldHausdorffTopology etale ⟨_, hY⟩) A :=
  fixedFieldHausdorffEtaleRestriction ⟨_, hY⟩
    ((CompatibleAtlasPresentation.localizedSaturationEquivalence (K := K.carrier)).counitIso.app
      Y) A

end SaturationInverse

end Langlands.Analytic.SpaceOverField
