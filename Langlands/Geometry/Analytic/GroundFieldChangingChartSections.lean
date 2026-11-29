import Langlands.Geometry.Analytic.AtlasChartSectionSaturation
import Langlands.Geometry.Analytic.GroundFieldExtensionChartSections
import Langlands.Geometry.Analytic.FixedFieldNormalization

/-! # Chart sections and pullback for analytic arrows with varying fields -/

noncomputable section

open CategoryTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic

open CompleteUltrametricField
open CompatibleAtlasPresentation (localizationFunctor localizedObjectEquiv)
open AffinoidAtlasPresentation.GroundFieldExtension.CompleteField
  (compatibleExtend compatibleExtendId compatibleExtendComp)

namespace CompleteUltrametricField

variable {K L M : CompleteUltrametricField.{u}}

private abbrev Q (K : CompleteUltrametricField.{u}) :
    K.CompatibleCategory.{u, v} ⥤ K.CompatibleAnalyticCategory.{u, v} :=
  localizationFunctor

private abbrev forgetAlgebra (K : CompleteUltrametricField.{u}) :
    CommAlgCat.{max u v} K ⥤ CommRingCat.{max u v} :=
  forget₂ (CommAlgCat K) CommRingCat

private abbrev originalSectionRings (K : CompleteUltrametricField.{u}) :
    K.CompatibleCategory.{u, v} ⥤ CommRingCat.{max u v}ᵒᵖ :=
  (CompatibleAtlasPresentation.chartSectionFunctor.{u, max u v, max u v} (K := K.carrier)).rightOp ⋙
    (forgetAlgebra.{u, v} K).op

/-- The contravariant full chart section rings at a fixed field. -/
abbrev chartSectionRings (K : CompleteUltrametricField.{u}) :
    K.CompatibleAnalyticCategory.{u, v} ⥤ CommRingCat.{max u v}ᵒᵖ :=
  (CompatibleAtlasPresentation.localizedChartSectionFunctor.{u, max u v, max u v}
    (K := K.carrier)).rightOp ⋙ (forgetAlgebra.{u, v} K).op

private theorem sectionRings_factor (K : CompleteUltrametricField.{u}) :
    Q.{u, v} K ⋙ chartSectionRings.{u, v} K = originalSectionRings.{u, v} K :=
  congrArg (fun F => F.rightOp ⋙ (forgetAlgebra.{u, v} K).op)
    (CompatibleAtlasPresentation.localizationFunctor_op_localizedChartSectionFunctor.{u,
      max u v, max u v} (K := K.carrier))

private theorem chartSectionRings_map {A B : K.CompatibleCategory.{u, v}} (g : A ⟶ B) :
    (chartSectionRings.{u, v} K).map ((Q.{u, v} K).map g) =
      (CommRingCat.ofHom (CompatibleAtlasPresentation.chartSectionPullback g).toRingHom).op :=
  Functor.congr_hom (sectionRings_factor.{u, v} K) g

private def extendSectionNat (e : K ⟶ L) :
    compatibleExtend.{u, v} e ⋙ originalSectionRings.{u, v} L ⟶ originalSectionRings.{u, v} K where
  app A := (CommRingCat.ofHom (extendChartSections.{u, v} e A)).op
  naturality _ _ g :=
    congrArg (fun h => (CommRingCat.ofHom h).op) (extendChartSections_naturality.{u, v} e g)

/-- Scalar extension of full sections, natural along all localized arrows. -/
def localizedExtendChartSections (e : K ⟶ L) :
    localizedExtend.{u, v} e ⋙ chartSectionRings.{u, v} L ⟶ chartSectionRings.{u, v} K := by
  have h : Q.{u, v} K ⋙ (localizedExtend.{u, v} e ⋙ chartSectionRings.{u, v} L) =
      compatibleExtend.{u, v} e ⋙ originalSectionRings.{u, v} L := by
    change (Q.{u, v} K ⋙ localizedExtend.{u, v} e) ⋙ chartSectionRings.{u, v} L = _
    rw [localizedExtend_factor]
    change compatibleExtend.{u, v} e ⋙ (Q.{u, v} L ⋙ chartSectionRings.{u, v} L) = _
    rw [sectionRings_factor]
  exact Localization.Construction.natTransExtension
    (eqToHom h ≫ extendSectionNat.{u, v} e ≫ eqToHom (sectionRings_factor.{u, v} K).symm)

theorem localizedExtendChartSections_app (e : K ⟶ L) (A : K.CompatibleCategory.{u, v}) :
    (localizedExtendChartSections.{u, v} e).app ((Q.{u, v} K).obj A) =
      (CommRingCat.ofHom (extendChartSections.{u, v} e A)).op := rfl

theorem localizedExtendChartSections_id (X : K.CompatibleAnalyticCategory.{u, v}) :
    (localizedExtendChartSections.{u, v} (𝟙 K)).app X =
      (chartSectionRings.{u, v} K).map ((localizedExtendId.{u, v} K).hom.app X) := by
  obtain ⟨A, rfl⟩ := (localizedObjectEquiv.{u, max u v, max u v} (K := K.carrier)).surjective X
  change (localizedExtendChartSections.{u, v} (𝟙 K)).app ((Q.{u, v} K).obj A) =
    (chartSectionRings.{u, v} K).map ((localizedExtendId.{u, v} K).hom.app ((Q.{u, v} K).obj A))
  rw [localizedExtendChartSections_app, localizedExtendId_hom_app, chartSectionRings_map]
  exact congrArg (fun h => (CommRingCat.ofHom h).op) (extendChartSections_id.{u, v} A)

/-- The scalar-extended section maps satisfy the tower identity with the
actual localized tower comparison. -/
theorem localizedExtendChartSections_comp (d : K ⟶ L) (e : L ⟶ M)
    (X : K.CompatibleAnalyticCategory.{u, v}) :
    (chartSectionRings.{u, v} M).map ((localizedExtendComp.{u, v} d e).hom.app X) ≫
      (localizedExtendChartSections.{u, v} e).app ((localizedExtend.{u, v} d).obj X) ≫
      (localizedExtendChartSections.{u, v} d).app X =
      (localizedExtendChartSections.{u, v} (d ≫ e)).app X := by
  obtain ⟨A, rfl⟩ := (localizedObjectEquiv.{u, max u v, max u v} (K := K.carrier)).surjective X
  change (chartSectionRings.{u, v} M).map
      ((localizedExtendComp.{u, v} d e).hom.app ((Q.{u, v} K).obj A)) ≫
    (localizedExtendChartSections.{u, v} e).app ((Q.{u, v} L).obj ((compatibleExtend.{u, v} d).obj A)) ≫
    (localizedExtendChartSections.{u, v} d).app ((Q.{u, v} K).obj A) =
    (localizedExtendChartSections.{u, v} (d ≫ e)).app ((Q.{u, v} K).obj A)
  rw [localizedExtendComp_hom_app, chartSectionRings_map,
    localizedExtendChartSections_app, localizedExtendChartSections_app,
    localizedExtendChartSections_app]
  exact congrArg (fun h => (CommRingCat.ofHom h).op) (extendChartSections_comp.{u, v} d e A)

end CompleteUltrametricField

namespace SpaceOverField

private def chartSectionMap {Y X : SpaceOverField.{u, v}} (f : Y ⟶ X) :
    (chartSectionRings.{u, v} Y.field).obj Y.space ⟶
      (chartSectionRings.{u, v} X.field).obj X.space :=
  (chartSectionRings.{u, v} Y.field).map (analyticMap f) ≫
    (localizedExtendChartSections.{u, v} (fieldMap f)).app X.space

/-- Pullback of the full chart section rings along varying-field analytic
morphisms. First extend sections along the field map, then use the analytic map. -/
def chartSectionRingFunctor : SpaceOverField.{u, v} ⥤ CommRingCat.{max u v}ᵒᵖ where
  obj X := (chartSectionRings.{u, v} X.field).obj X.space
  map f := chartSectionMap f
  map_id X := by
    let S := chartSectionRings.{u, v} X.field
    let e := (localizedExtendId.{u, v} X.field).app X.space
    change S.map e.inv ≫ (localizedExtendChartSections.{u, v} (𝟙 X.field)).app X.space = _
    rw [localizedExtendChartSections_id]
    exact ((S.mapIso e).inv_hom_id)
  map_comp {Z Y X} f g := by
    let e := fieldMap f
    let d := fieldMap g
    let α := analyticMap f
    let β := analyticMap g
    let S := chartSectionRings.{u, v} Z.field
    let T := chartSectionRings.{u, v} Y.field
    let i := (localizedExtendComp.{u, v} d e).app X.space
    let p := localizedExtendChartSections.{u, v} e
    let q := localizedExtendChartSections.{u, v} d
    change S.map (α ≫ (localizedExtend.{u, v} e).map β ≫ i.inv) ≫
        (localizedExtendChartSections.{u, v} (d ≫ e)).app X.space =
      (S.map α ≫ p.app Y.space) ≫ T.map β ≫ q.app X.space
    have ht := localizedExtendChartSections_comp.{u, v} d e X.space
    change S.map i.hom ≫ p.app ((localizedExtend.{u, v} d).obj X.space) ≫ q.app X.space = _ at ht
    have hn := p.naturality β
    change S.map ((localizedExtend.{u, v} e).map β) ≫ p.app ((localizedExtend.{u, v} d).obj X.space) =
      p.app Y.space ≫ T.map β at hn
    have hi : S.map i.inv ≫ (localizedExtendChartSections.{u, v} (d ≫ e)).app X.space =
        p.app ((localizedExtend.{u, v} d).obj X.space) ≫ q.app X.space :=
      (congrArg (fun r => S.map i.inv ≫ r) ht.symm).trans ((S.mapIso i).inv_hom_id_assoc _)
    rw [S.map_comp α _, S.map_comp ((localizedExtend.{u, v} e).map β) i.inv]
    simp only [Category.assoc]
    rw [hi, ← Category.assoc (S.map ((localizedExtend.{u, v} e).map β)), hn, Category.assoc]

/-- The contravariant presheaf of full chart sections on the category
of spaces with varying ground fields. -/
abbrev chartSectionPresheaf : SpaceOverField.{u, v}ᵒᵖ ⥤ CommRingCat.{max u v} :=
  chartSectionRingFunctor.{u, v}.leftOp

/-- On the fixed-field fibre the scalar unit cancels its inverse in the
analytic component of the inclusion. -/
theorem chartSectionRingFunctor_map_fixedField {K : CompleteUltrametricField.{u}}
    {X Y : K.CompatibleAnalyticCategory.{u, v}} (f : X ⟶ Y) :
    chartSectionRingFunctor.{u, v}.map ((fixedFieldAnalyticInclusion.{u, v} K).map f) =
      (chartSectionRings.{u, v} K).map f := by
  let S := chartSectionRings.{u, v} K
  let e := (localizedExtendId.{u, v} K).app Y
  change S.map (f ≫ e.inv) ≫ (localizedExtendChartSections.{u, v} (𝟙 K)).app Y = _
  rw [S.map_comp, localizedExtendChartSections_id, Category.assoc]
  exact (congrArg (S.map f ≫ ·) (S.mapIso e).inv_hom_id).trans (Category.comp_id _)

/-- The full chart section ring of the given analytic space. -/
abbrev ChartSections (X : SpaceOverField.{u, v}) :=
  chartSectionPresheaf.{u, v}.obj (Opposite.op X)

namespace ChartSections

variable {X Y Z : SpaceOverField.{u, v}}

/-- Pullback of a chart section along an actual field-changing analytic arrow. -/
abbrev pullback (f : X ⟶ Y) : ChartSections Y →+* ChartSections X :=
  (chartSectionPresheaf.map f.op).hom

@[simp]
theorem pullback_id : pullback (𝟙 X) = RingHom.id (ChartSections X) :=
  congrArg CommRingCat.Hom.hom (chartSectionPresheaf.map_id (Opposite.op X))

theorem pullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullback (f ≫ g) = (pullback f).comp (pullback g) :=
  congrArg CommRingCat.Hom.hom (chartSectionPresheaf.map_comp g.op f.op)

set_option maxHeartbeats 600000 in
/-- On an arrow into a scalar-extended target supplied by a strong map,
pullback is scalar extension followed by the original bounded pullback. -/
theorem pullback_homMk_localizationFunctor_map
    {K L : CompleteUltrametricField.{u}} (e : K ⟶ L)
    {A : L.CompatibleCategory.{u, v}} {B : K.CompatibleCategory.{u, v}}
    (f : A ⟶ (compatibleExtend.{u, v} e).obj B) :
    (show B.presentation.atlas.ChartSections →+* A.presentation.atlas.ChartSections from
      pullback.{u, v} (homMk (Y := withField.{u, v} L (localizationFunctor.obj A))
        (X := withField.{u, v} K (localizationFunctor.obj B)) e (localizationFunctor.map f))) =
      (CompatibleAtlasPresentation.chartSectionPullback f).toRingHom.comp
        (extendChartSections.{u, v} e B) := by
  change (((chartSectionRings.{u, v} L).map (localizationFunctor.map f) ≫
    (localizedExtendChartSections.{u, v} e).app (localizationFunctor.obj B)).unop).hom = _
  rw [chartSectionRings_map, localizedExtendChartSections_app]
  rfl

set_option maxHeartbeats 600000 in
/-- A strong map viewed as a fixed-field analytic arrow pulls sections back
by its original complete bounded chart maps. -/
theorem pullback_fixedField_map {K : CompleteUltrametricField.{u}}
    {A B : K.CompatibleCategory.{u, v}} (f : A ⟶ B) :
    (show B.presentation.atlas.ChartSections →+* A.presentation.atlas.ChartSections from
      pullback.{u, v} ((fixedFieldAnalyticInclusion.{u, v} K).map (localizationFunctor.map f))) =
      (CompatibleAtlasPresentation.chartSectionPullback f).toRingHom := by
  change (chartSectionRingFunctor.{u, v}.map
    ((fixedFieldAnalyticInclusion.{u, v} K).map (localizationFunctor.map f))).unop.hom = _
  rw [chartSectionRingFunctor_map_fixedField, chartSectionRings_map]
  rfl

end ChartSections

end SpaceOverField
end Langlands.Analytic
