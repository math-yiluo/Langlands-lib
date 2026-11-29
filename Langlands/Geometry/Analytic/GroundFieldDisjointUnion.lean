import Langlands.Geometry.Analytic.FixedFieldNormalization
import Langlands.Geometry.Analytic.LocalizedDisjointUnion

/-! # Disjoint unions and descent over a common field embedding -/

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite

universe u v z

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField
open CompatibleAtlasPresentation (localizedSaturationEquivalence)

variable {K : CompleteUltrametricField.{u}} {J : Type z}
  (A : J → K.CompatibleAnalyticCategory.{u, max z v})

set_option backward.isDefEq.respectTransparency false

private abbrev saturatedCofan :=
  let E := localizedSaturationEquivalence.{u, max u z v} (K := K.carrier)
  SaturatedAtlasPresentation.localizedSigmaCofan fun j => E.functor.obj (A j)

private def saturatedCofanIsColimit : IsColimit (saturatedCofan A) :=
  SaturatedAtlasPresentation.isColimitLocalizedSigmaCofan _

/-- The analytic disjoint union in the compatible category over `K`, obtained
from the actual disjoint union of the saturated presentations. -/
def fixedFieldCofan : Cofan A :=
  let E := localizedSaturationEquivalence.{u, max u z v} (K := K.carrier)
  Cofan.mk (E.inverse.obj (saturatedCofan A).pt) fun j =>
    E.functor.preimage ((saturatedCofan A).inj j ≫ (E.counitIso.app _).inv)

/-- The comparison to the saturated analytic disjoint union. -/
def fixedFieldCofanIso :
    (localizedSaturationEquivalence.{u, max u z v} (K := K.carrier)).functor.obj
      (fixedFieldCofan A).pt ≅ (saturatedCofan A).pt :=
  (localizedSaturationEquivalence.{u, max u z v} (K := K.carrier)).counitIso.app _

@[reassoc (attr := simp)]
theorem map_fixedFieldCofan_inj (j : J) :
    (localizedSaturationEquivalence.{u, max u z v} (K := K.carrier)).functor.map
      ((fixedFieldCofan A).inj j) ≫ (fixedFieldCofanIso A).hom =
      (saturatedCofan A).inj j := by
  let F := (localizedSaturationEquivalence.{u, max u z v} (K := K.carrier)).functor
  change F.map (F.preimage
    ((saturatedCofan A).inj j ≫ (fixedFieldCofanIso A).inv)) ≫
      (fixedFieldCofanIso A).hom = _
  rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The compatible disjoint union is a coproduct in the analytic fibre. -/
def fixedFieldCofanIsColimit : IsColimit (fixedFieldCofan A) := by
  let F := (localizedSaturationEquivalence.{u, max u z v} (K := K.carrier)).functor
  let S := saturatedCofan A
  let hS := saturatedCofanIsColimit A
  let i := fixedFieldCofanIso A
  let lift (c : Cofan A) := Cofan.IsColimit.desc hS fun j => F.map (c.inj j)
  refine Cofan.IsColimit.mk _ (fun c => F.preimage (i.hom ≫ lift c)) ?_ ?_
  · intro c j
    apply F.map_injective
    rw [Functor.map_comp, Functor.map_preimage, ← Category.assoc, map_fixedFieldCofan_inj]
    exact Cofan.IsColimit.fac hS _ j
  · intro c f hf
    apply F.map_injective
    rw [Functor.map_preimage]
    have h : i.inv ≫ F.map f = lift c := by
      apply Cofan.IsColimit.hom_ext hS
      intro j
      rw [Cofan.IsColimit.fac hS _ j, ← map_fixedFieldCofan_inj A j]
      rw [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, hf j]
    rw [← h, Iso.hom_inv_id_assoc]

/-- The union regarded as an object of the varying-field category. -/
abbrev fixedFieldUnion : SpaceOverField.{u, max z v} :=
  withField K (fixedFieldCofan A).pt

/-- Include a component using the identity map of the field. -/
def fixedFieldUnionInclusion (j : J) : withField K (A j) ⟶ fixedFieldUnion A :=
  (fixedFieldAnalyticInclusion K).map ((fixedFieldCofan A).inj j)

@[simp]
theorem fieldMap_fixedFieldUnionInclusion (j : J) :
    fieldMap (fixedFieldUnionInclusion A j) = 𝟙 K := rfl

section ScalarExtensionFactor

variable {Y : SpaceOverField.{u, v}} (e : Y.field ⟶ K)

private theorem homLift_of_fieldMap {B : K.CompatibleAnalyticCategory.{u, v}}
    (f : withField K B ⟶ Y) (h : fieldMap f = e) :
    fieldProjection.IsHomLift e.op f := by
  have he : fieldProjection.map f = e.op := congrArg Quiver.Hom.op h
  rw [← he]
  exact IsHomLift.map fieldProjection f

private def toScalarExtension {B : K.CompatibleAnalyticCategory.{u, v}}
    (f : withField K B ⟶ Y) (h : fieldMap f = e) :
    withField K B ⟶ withField K ((localizedExtend e).obj Y.space) :=
  letI := scalarExtensionArrow_isStronglyCartesian Y e
  letI := homLift_of_fieldMap e f h
  IsStronglyCartesian.map fieldProjection e.op (scalarExtensionArrow Y e)
    (g := 𝟙 (op K)) (Category.id_comp e.op).symm f

private theorem toScalarExtension_fac {B : K.CompatibleAnalyticCategory.{u, v}}
    (f : withField K B ⟶ Y) (h : fieldMap f = e) :
    toScalarExtension e f h ≫ scalarExtensionArrow Y e = f := by
  let := scalarExtensionArrow_isStronglyCartesian Y e
  let := homLift_of_fieldMap e f h
  exact IsStronglyCartesian.fac _ _ _ _ _

private theorem fieldMap_toScalarExtension {B : K.CompatibleAnalyticCategory.{u, v}}
    (f : withField K B ⟶ Y) (h : fieldMap f = e) :
    fieldMap (toScalarExtension e f h) = 𝟙 K := by
  let := scalarExtensionArrow_isStronglyCartesian Y e
  let := homLift_of_fieldMap e f h
  let : fieldProjection.IsHomLift (𝟙 (op K)) (toScalarExtension e f h) :=
    IsStronglyCartesian.map_isHomLift _ _ _ _ _
  exact congrArg Quiver.Hom.unop (IsHomLift.eq_of_isHomLift fieldProjection
    (a := withField K B) (b := withField K ((localizedExtend e).obj Y.space))
    (𝟙 (op K)) (toScalarExtension e f h)).symm

private abbrev relativeComponent {B : K.CompatibleAnalyticCategory.{u, v}}
    (f : withField K B ⟶ Y) (h : fieldMap f = e) :
    B ⟶ (localizedExtend e).obj Y.space :=
  toFixedFieldMap (toScalarExtension e f h) (fieldMap_toScalarExtension e f h)

private theorem relativeComponent_fac {B : K.CompatibleAnalyticCategory.{u, v}}
    (f : withField K B ⟶ Y) (h : fieldMap f = e) :
    (fixedFieldAnalyticInclusion K).map (relativeComponent e f h) ≫
      scalarExtensionArrow Y e = f := by
  rw [relativeComponent, fixedFieldAnalyticInclusion_map_toFixedFieldMap, toScalarExtension_fac]

private theorem relativeComponent_comp {B C : K.CompatibleAnalyticCategory.{u, v}}
    (a : B ⟶ C) (f : withField K C ⟶ Y) (hf : fieldMap f = e) :
    relativeComponent e ((fixedFieldAnalyticInclusion K).map a ≫ f)
      (by rw [fieldMap_comp, hf]; exact Category.comp_id _) =
      a ≫ relativeComponent e f hf := by
  let F := fixedFieldAnalyticInclusion K
  let p := relativeComponent e (F.map a ≫ f) (by
    rw [fieldMap_comp, hf]
    exact Category.comp_id _)
  let q := relativeComponent e f hf
  apply F.map_injective
  let := scalarExtensionArrow_isStronglyCartesian Y e
  change F.map p = F.map (a ≫ q)
  rw [Functor.map_comp]
  let : fieldProjection.IsHomLift (𝟙 (op K)) (F.map p) :=
    homLift_of_fieldMap (𝟙 K) (F.map p) rfl
  let : fieldProjection.IsHomLift (𝟙 (op K)) (F.map a ≫ F.map q) :=
    homLift_of_fieldMap (𝟙 K) (F.map a ≫ F.map q)
      ((fieldMap_comp _ _).trans (Category.comp_id _))
  apply IsStronglyCartesian.ext fieldProjection e.op (scalarExtensionArrow Y e) (𝟙 (op K))
  rw [Category.assoc, show p = relativeComponent e _ _ from rfl, relativeComponent_fac]
  exact (congrArg (F.map a ≫ ·) (relativeComponent_fac e f hf)).symm

end ScalarExtensionFactor

variable {Y : SpaceOverField.{u, max z v}} (e : Y.field ⟶ K)

/-- A family of arrows with common coefficient embedding descends to the
analytic disjoint union over that embedding. -/
def fixedFieldUnionDesc (f : ∀ j, withField K (A j) ⟶ Y) (h : ∀ j, fieldMap (f j) = e) :
    fixedFieldUnion A ⟶ Y :=
  (fixedFieldAnalyticInclusion K).map (Cofan.IsColimit.desc (fixedFieldCofanIsColimit A)
    fun j => relativeComponent e (f j) (h j)) ≫ scalarExtensionArrow Y e

@[simp]
theorem fieldMap_fixedFieldUnionDesc (f : ∀ j, withField K (A j) ⟶ Y)
    (h : ∀ j, fieldMap (f j) = e) :
    fieldMap (fixedFieldUnionDesc A e f h) = e := by
  rw [fixedFieldUnionDesc, fieldMap_comp]
  exact Category.comp_id _

@[reassoc (attr := simp)]
theorem fixedFieldUnionInclusion_desc (f : ∀ j, withField K (A j) ⟶ Y)
    (h : ∀ j, fieldMap (f j) = e) (j : J) :
    fixedFieldUnionInclusion A j ≫ fixedFieldUnionDesc A e f h = f j := by
  rw [fixedFieldUnionInclusion, fixedFieldUnionDesc, ← Category.assoc, ← Functor.map_comp,
    Cofan.IsColimit.fac (fixedFieldCofanIsColimit A), relativeComponent_fac]

/-- Arrows over a common coefficient embedding are equal if their
restrictions to every component agree. -/
theorem fixedFieldUnion_hom_ext {f g : fixedFieldUnion A ⟶ Y}
    (hf : fieldMap f = e) (hg : fieldMap g = e)
    (h : ∀ j, fixedFieldUnionInclusion A j ≫ f = fixedFieldUnionInclusion A j ≫ g) :
    f = g := by
  have he : relativeComponent e f hf = relativeComponent e g hg := by
    apply Cofan.IsColimit.hom_ext (fixedFieldCofanIsColimit A)
    intro j
    rw [← relativeComponent_comp e _ f hf, ← relativeComponent_comp e _ g hg]
    have heq := h j
    change (fixedFieldAnalyticInclusion K).map ((fixedFieldCofan A).inj j) ≫ f =
      (fixedFieldAnalyticInclusion K).map ((fixedFieldCofan A).inj j) ≫ g at heq
    congr 1
  calc
    f = _ := (relativeComponent_fac e f hf).symm
    _ = _ := congrArg (fun a =>
      (fixedFieldAnalyticInclusion K).map a ≫ scalarExtensionArrow Y e) he
    _ = g := relativeComponent_fac e g hg

end Langlands.Analytic.SpaceOverField
