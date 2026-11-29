import Langlands.Geometry.Analytic.GroundFieldChangingEtaleSite

/-! # The inclusion of a fixed-field étale site -/

noncomputable section

open CategoryTheory Opposite
open Langlands.Analytic.CompatibleAtlasPresentation (localizedSaturationFunctor)
open Langlands.Analytic.SaturatedAtlasPresentation (etale)

universe u v

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField

variable {K : CompleteUltrametricField.{u}} {X : K.CompatibleAnalyticCategory.{u, v}}

private abbrev fibreInclusion (K : CompleteUltrametricField.{u}) :
    K.CompatibleAnalyticCategory.{u, v} ⥤ SpaceOverField.{u, v} :=
  Pseudofunctor.CoGrothendieck.ι scalarExtensionPseudofunctor (op K)

private theorem fixedFieldMap_injective {Y Z : K.CompatibleAnalyticCategory.{u, v}} :
    Function.Injective (fixedFieldMap (Y := Y) (X := Z)) := by
  intro f g h
  have h' := ((Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).mp h).2
  change f ≫ (localizedExtendId K).inv.app Z =
    (g ≫ (localizedExtendId K).inv.app Z) ≫ eqToHom _ at h'
  simpa only [eqToHom_refl, Category.comp_id, cancel_mono] using h'

private theorem exists_fixedFieldMap_of_fieldMap_eq_id
    {Y Z : K.CompatibleAnalyticCategory.{u, v}} (f : withField K Y ⟶ withField K Z)
    (hf : fieldMap f = 𝟙 K) : ∃ g : Y ⟶ Z, fixedFieldMap g = f := by
  obtain ⟨b, a⟩ := f
  change b.unop = 𝟙 K at hf
  have hb : b = 𝟙 (op K) := congrArg Quiver.Hom.op hf
  subst b
  change Y ⟶ (localizedExtend (𝟙 K)).obj Z at a
  refine ⟨a ≫ (localizedExtendId K).hom.app Z, ?_⟩
  refine Pseudofunctor.CoGrothendieck.Hom.ext
    (fixedFieldMap (a ≫ (localizedExtendId K).hom.app Z)) (homMk (𝟙 K) a) rfl ?_
  change (a ≫ (localizedExtendId K).hom.app Z) ≫
    (localizedExtendId K).inv.app Z = a ≫ eqToHom rfl
  simp only [Category.assoc, Iso.hom_inv_id_app, eqToHom_refl, Category.comp_id]

/-- Étale test arrows over the fixed field, read on their saturated presentations. -/
abbrev FixedFieldEtaleSite (X : K.CompatibleAnalyticCategory.{u, v}) :=
  (etale.inverseImage (localizedSaturationFunctor (K := K.carrier))).Over ⊤ X

/-- Regard each ordinary étale test arrow as a varying-field arrow with identity
coefficient map. -/
def fixedFieldEtaleInclusion (X : K.CompatibleAnalyticCategory.{u, v}) :
    FixedFieldEtaleSite X ⥤ VaryingFieldEtaleSite (withField K X) where
  obj U := MorphismProperty.Over.mk ⊤ (fixedFieldMap U.hom)
    (varyingFieldEtale_fixedFieldMap U.hom U.prop)
  map f := MorphismProperty.Over.homMk (fixedFieldMap f.left) (by
    change (fibreInclusion K).map f.left ≫ (fibreInclusion K).map _ = (fibreInclusion K).map _
    rw [← (fibreInclusion K).map_comp, MorphismProperty.Over.w])
  map_id U := MorphismProperty.Over.Hom.ext ((fibreInclusion K).map_id U.left)
  map_comp f g := MorphismProperty.Over.Hom.ext ((fibreInclusion K).map_comp f.left g.left)

instance : (fixedFieldEtaleInclusion X).Faithful where
  map_injective h :=
    MorphismProperty.Over.Hom.ext (fixedFieldMap_injective (congrArg (fun f => f.left) h))

instance : (fixedFieldEtaleInclusion X).Full where
  map_surjective {U V} f := by
    have h := congrArg (fun g => fieldProjection.map g) (MorphismProperty.Over.w f)
    change f.left.base ≫ 𝟙 (op K) = 𝟙 (op K) at h
    have hb : f.left.base = 𝟙 (op K) := (Category.comp_id _).symm.trans h
    have hf : fieldMap f.left = 𝟙 K := congrArg Quiver.Hom.unop hb
    obtain ⟨g, hg⟩ := exists_fixedFieldMap_of_fieldMap_eq_id f.left hf
    refine ⟨MorphismProperty.Over.homMk g ?_, MorphismProperty.Over.Hom.ext hg⟩
    apply fixedFieldMap_injective
    change (fibreInclusion K).map (g ≫ V.hom) = (fibreInclusion K).map U.hom
    rw [(fibreInclusion K).map_comp]
    change fixedFieldMap g ≫ ((fixedFieldEtaleInclusion X).obj V).hom =
      ((fixedFieldEtaleInclusion X).obj U).hom
    rw [hg, MorphismProperty.Over.w]

/-- The fixed-field points of a test object, with their usual maps. -/
def fixedFieldEtalePoints (X : K.CompatibleAnalyticCategory.{u, v}) :
    FixedFieldEtaleSite X ⥤ Type (max u v) :=
  MorphismProperty.Over.forget _ ⊤ X ⋙ Over.forget X ⋙ K.underlyingSpace ⋙ forget _

/-- The ordinary jointly surjective coverings in the compatible presentation. -/
def fixedFieldEtalePrecoverage (X : K.CompatibleAnalyticCategory.{u, v}) :
    Precoverage (FixedFieldEtaleSite X) :=
  Types.jointlySurjectivePrecoverage.comap (fixedFieldEtalePoints X)

private theorem underlyingSpaceFunctor_fixedFieldMap {Y Z : K.CompatibleAnalyticCategory.{u, v}}
    (f : Y ⟶ Z) :
    underlyingSpaceFunctor.map (fixedFieldMap f) = K.underlyingSpace.map f := by
  change underlyingAnalyticMap (𝟙 K) (f ≫ (localizedExtendId K).inv.app Z) = _
  rw [underlyingAnalyticMap, localizedExtendProjection_id, ← K.underlyingSpace.map_comp,
    Category.assoc, Iso.inv_hom_id_app]
  change K.underlyingSpace.map (f ≫ 𝟙 Z) = _
  rw [Category.comp_id]

theorem fixedFieldEtaleInclusion_points :
    fixedFieldEtaleInclusion X ⋙ varyingFieldEtalePoints (withField K X) = fixedFieldEtalePoints X := by
  fapply CategoryTheory.Functor.ext
  · intro U
    rfl
  · intro U V f
    simp only [CategoryTheory.Functor.comp_map, fixedFieldEtalePoints, varyingFieldEtalePoints,
      fixedFieldEtaleInclusion, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact congrArg (fun a => (forget TopCat).map a)
      (underlyingSpaceFunctor_fixedFieldMap f.left)

/-- A family in the fixed-field site covers precisely when its image covers. -/
theorem fixedFieldEtalePrecoverage_eq_comap :
    fixedFieldEtalePrecoverage X =
      (varyingFieldEtalePrecoverage (withField K X)).comap (fixedFieldEtaleInclusion X) := by
  rw [varyingFieldEtalePrecoverage, ← Precoverage.comap_comp,
    fixedFieldEtaleInclusion_points, fixedFieldEtalePrecoverage]

/-- Isometric change of the ground field identifies the two étale sites via
the fixed-field inclusion. -/
def FixedFieldEtaleComparisonStatement : Prop :=
  ∀ (K : CompleteUltrametricField.{u}) (X : K.CompatibleAnalyticCategory.{u, v}),
    let F := fixedFieldEtaleInclusion X
    let J := (fixedFieldEtalePrecoverage X).toGrothendieck
    let J' := varyingFieldEtaleTopology (withField K X)
    F.IsEquivalence ∧ F.IsContinuous J J' ∧ F.IsCocontinuous J J'

end Langlands.Analytic.SpaceOverField
