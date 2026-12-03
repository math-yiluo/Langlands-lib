import Langlands.Geometry.Analytic.SchemeAnalytificationScalarExtensionDomains

/-! # Scalar extension of the localized analytification of a separated scheme -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analytic.SchemeAnalytification.Localized

open AffineAnalytification SaturatedAtlasPresentation
open AffinoidAtlasPresentation.GroundFieldExtension (localizedFunctor)

variable (K L : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
  {X : Scheme} (f : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f]

local notation "fL" => baseChangedStructure (K := L) f
local notation "scaledModel" => scalarExtendedModel K L f
local notation "changedModel" => model L fL
local notation "scaled" U => scalarExtendedChart K L f U
local notation "changed" U => baseChangedAnalyticChart K L f U
local notation "compareChart" U => scalarExtensionChartDomainIso K L f U

private theorem comparison_inv_restriction {U V : X.affineOpens} (h : (U : X.Opens) ≤ V) :
    localizedDomainMap (baseChangedAnalyticChart_mono K L f h) ≫ (compareChart V).inv =
      (compareChart U).inv ≫ localizedDomainMap (scalarExtendedChart_mono K L f h) := by
  apply (cancel_mono (compareChart V).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    scalarExtensionChartDomainIso_naturality K L f h, Iso.inv_hom_id_assoc]

private theorem comparison_hom_agrees {U V : X.affineOpens}
    {D : (scaledModel).AnalyticDomain} (hD : (scaled U) = D) (h : (U : X.Opens) ≤ V)
    (k : D ≤ scaled V) :
    localizedDomainMap k ≫ ((compareChart V).hom ≫ (changedModel).localizedDomainInclusion (changed V)) =
      eqToHom (congrArg (fun E => localizationFunctor.obj ((scaledModel).domain E)) hD.symm) ≫
        (compareChart U).hom ≫ (changedModel).localizedDomainInclusion (changed U) := by
  subst D
  rw [eqToHom_refl, Category.id_comp, ← Category.assoc, scalarExtensionChartDomainIso_naturality K L f h,
    Category.assoc, localizedDomainMap_inclusion]

private theorem comparison_inv_agrees {U V : X.affineOpens}
    {D : (changedModel).AnalyticDomain} (hD : (changed U) = D) (h : (U : X.Opens) ≤ V)
    (k : D ≤ changed V) :
    localizedDomainMap k ≫ ((compareChart V).inv ≫ (scaledModel).localizedDomainInclusion (scaled V)) =
      eqToHom (congrArg (fun E => localizationFunctor.obj ((changedModel).domain E)) hD.symm) ≫
        (compareChart U).inv ≫ (scaledModel).localizedDomainInclusion (scaled U) := by
  subst D
  rw [eqToHom_refl, Category.id_comp, ← Category.assoc, comparison_inv_restriction K L f h, Category.assoc,
    localizedDomainMap_inclusion]

variable [IsSeparated f]

private def comparisonFamily :
    LocalizedDomainMatchingFamily scaledModel changedModel (scalarExtendedChart K L f) where
  localMap U := (compareChart U).hom ≫ (changedModel).localizedDomainInclusion (changed U)
  overlap U V := (comparison_hom_agrees K L f (scalarExtendedChart_inter K L f U V)
      inf_le_left inf_le_left).trans
    (comparison_hom_agrees K L f (scalarExtendedChart_inter K L f U V)
      inf_le_right inf_le_right).symm

private def inverseFamily :
    LocalizedDomainMatchingFamily changedModel scaledModel (baseChangedAnalyticChart K L f) where
  localMap U := (compareChart U).inv ≫ (scaledModel).localizedDomainInclusion (scaled U)
  overlap U V := (comparison_inv_agrees K L f (baseChangedAnalyticChart_inter K L f U V)
      inf_le_left inf_le_left).trans
    (comparison_inv_agrees K L f (baseChangedAnalyticChart_inter K L f U V)
      inf_le_right inf_le_right).symm

private def comparisonHom : localizationFunctor.obj scaledModel ⟶ localizationFunctor.obj changedModel :=
  (comparisonFamily K L f).glue (scalarExtendedChart_cover K L f)

private def comparisonInv : localizationFunctor.obj changedModel ⟶ localizationFunctor.obj scaledModel :=
  (inverseFamily K L f).glue (baseChangedAnalyticChart_cover K L f)

private theorem comparisonHom_restrict (U : X.affineOpens) :
    (scaledModel).localizedDomainInclusion (scaled U) ≫ comparisonHom K L f =
      (compareChart U).hom ≫ (changedModel).localizedDomainInclusion (changed U) :=
  (comparisonFamily K L f).glue_restrict (scalarExtendedChart_cover K L f) U

private theorem comparisonInv_restrict (U : X.affineOpens) :
    (changedModel).localizedDomainInclusion (changed U) ≫ comparisonInv K L f =
      (compareChart U).inv ≫ (scaledModel).localizedDomainInclusion (scaled U) :=
  (inverseFamily K L f).glue_restrict (baseChangedAnalyticChart_cover K L f) U

private theorem glue_comp_on_chart {A B C D : LocalizedCategory.{0, 0, 0} (K := L)}
    (e : A ≅ B) (i : A ⟶ C) (j : B ⟶ D) (φ : C ⟶ D) (ψ : D ⟶ C)
    (hφ : i ≫ φ = e.hom ≫ j) (hψ : j ≫ ψ = e.inv ≫ i) :
    i ≫ (φ ≫ ψ) = i ≫ 𝟙 C := by
  rw [← Category.assoc, hφ, Category.assoc, hψ, Iso.hom_inv_id_assoc, Category.comp_id]

/-- Localized scalar extension commutes with analytification of an actual
 separated scheme locally of finite type. -/
def schemeScalarExtensionIso : (localizedFunctor K L).obj (object K f) ≅ object L fL where
  hom := comparisonHom K L f
  inv := comparisonInv K L f
  hom_inv_id := by
    apply localizedHom_ext_of_domainCover (scalarExtendedChart K L f)
      (scalarExtendedChart_cover K L f)
    intro U
    exact glue_comp_on_chart L (compareChart U) _ _ _ _
      (comparisonHom_restrict K L f U) (comparisonInv_restrict K L f U)
  inv_hom_id := by
    apply localizedHom_ext_of_domainCover (baseChangedAnalyticChart K L f)
      (baseChangedAnalyticChart_cover K L f)
    intro U
    exact glue_comp_on_chart L (compareChart U).symm _ _ _ _
      (comparisonInv_restrict K L f U) (comparisonHom_restrict K L f U)

/-- The isomorphism recovers the original localized chart comparison on every
 scalar-extended affine inclusion. -/
@[reassoc]
theorem schemeScalarExtensionIso_chartInclusion (U : X.affineOpens) :
    (localizedFunctor K L).map (chartInclusion K f U) ≫ (schemeScalarExtensionIso K L f).hom =
      (chartScalarExtensionIso K L f U).hom ≫ chartInclusion L fL (baseChangedChart f U) := by
  change (localizedFunctor K L).map (chartInclusion K f U) ≫ comparisonHom K L f = _
  rw [← scalarExtendedChartIso_hom_inclusion, Category.assoc, comparisonHom_restrict,
    ← Category.assoc, scalarExtendedChartIso_hom_domainIso, baseChangedAnalyticChartIso_hom_inclusion]

end Langlands.Analytic.SchemeAnalytification.Localized
