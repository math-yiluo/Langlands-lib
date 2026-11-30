import Langlands.Geometry.Analytic.FixedFieldEtaleComparison
import Langlands.Geometry.Analytic.FixedFieldTestNormalization
import Langlands.Geometry.Analytic.LocalizedSaturationEquivalence

/-! # Passing between compatible, saturated and varying-field tests -/

noncomputable section

open CategoryTheory
open Langlands.Analytic.CompatibleAtlasPresentation
  (localizedSaturationFunctor localizedSaturationEquivalence_spaceFunctor)
open Langlands.Analytic.SaturatedAtlasPresentation
  (GroundFieldExtensionEtaleStatement LocalizedCategory etale quasiEtale)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic.SpaceOverField

variable {K : CompleteUltrametricField.{u}} (X : K.CompatibleAnalyticCategory.{u, v})

private abbrev sat :
    K.CompatibleAnalyticCategory.{u, v} ⥤
      LocalizedCategory.{u, max u v, max u v} (K := K.carrier) :=
  localizedSaturationFunctor

/-- The topological domains and maps of tests in a fixed analytic fibre. -/
abbrev fixedFieldSiteSpaces (P : MorphismProperty K.CompatibleAnalyticCategory.{u, v}) :
    P.Over ⊤ X ⥤ TopCat.{max u v} :=
  MorphismProperty.Over.forget _ _ X ⋙ Over.forget X ⋙ K.underlyingSpace

/-- Saturate the structural arrows and the triangles over the base. -/
def fixedFieldSaturationOver (P : MorphismProperty (LocalizedCategory.{u, max u v, max u v}
    (K := K.carrier))) :
    (P.inverseImage (sat (K := K))).Over ⊤ X ⥤ P.Over ⊤ ((sat (K := K)).obj X) where
  obj U := MorphismProperty.Over.mk ⊤ ((sat (K := K)).map U.hom) U.prop
  map {U V} f := MorphismProperty.Over.homMk ((sat (K := K)).map f.left) (by
    change (sat (K := K)).map f.left ≫ (sat (K := K)).map V.hom =
      (sat (K := K)).map U.hom
    rw [← Functor.map_comp, MorphismProperty.Over.w])
  map_id U := by
    apply MorphismProperty.Over.Hom.ext
    change (sat (K := K)).map (𝟙 U.left) = 𝟙 _
    exact (sat (K := K)).map_id _
  map_comp f g := MorphismProperty.Over.Hom.ext ((sat (K := K)).map_comp f.left g.left)

variable (P : MorphismProperty (LocalizedCategory.{u, max u v, max u v} (K := K.carrier)))

instance : (fixedFieldSaturationOver X P).Faithful where
  map_injective h :=
    MorphismProperty.Over.Hom.ext ((sat (K := K)).map_injective (congrArg (·.left) h))

instance : (fixedFieldSaturationOver X P).Full where
  map_surjective {U V} f := by
    let F := sat (K := K)
    let g := F.preimage f.left
    have hg : F.map g = f.left := F.map_preimage f.left
    refine ⟨MorphismProperty.Over.homMk g ?_, MorphismProperty.Over.Hom.ext hg⟩
    apply F.map_injective
    rw [Functor.map_comp, hg]
    exact MorphismProperty.Over.w f

instance [P.RespectsIso] : (fixedFieldSaturationOver X P).EssSurj where
  mem_essImage U := by
    let F := sat (K := K)
    let e := F.objObjPreimageIso U.left
    let g := F.preimage (e.hom ≫ U.hom)
    have hg : F.map g = e.hom ≫ U.hom := F.map_preimage _
    have hP : P (F.map g) := by
      rw [hg]
      exact MorphismProperty.RespectsIso.precomp P e.hom U.hom U.prop
    exact ⟨MorphismProperty.Over.mk ⊤ g hP, ⟨MorphismProperty.Over.isoMk e hg.symm⟩⟩

/-- Saturation retains the underlying spaces of tests and their continuous maps. -/
theorem fixedFieldSaturationOver_spaces :
    fixedFieldSaturationOver X P ⋙
        (MorphismProperty.Over.forget _ _ _ ⋙ Over.forget _ ⋙
          SaturatedAtlasPresentation.localizedSpaceFunctor) =
      fixedFieldSiteSpaces X (P.inverseImage (sat (K := K))) := by
  exact congrArg
    (fun T => (MorphismProperty.Over.forget (P.inverseImage (sat (K := K))) ⊤ X ⋙
      Over.forget X) ⋙ T)
    (localizedSaturationEquivalence_spaceFunctor (K := K.carrier))

/-- A normalized varying-field étale arrow gives a representative in the
fixed-field étale site. -/
theorem fixedFieldEtaleInclusion_essSurj
    (h : GroundFieldExtensionEtaleStatement.{u, u, max u v}) :
    (fixedFieldEtaleInclusion X).EssSurj where
  mem_essImage U := by
    obtain ⟨V, g, l, hg, hl⟩ := exists_fixedFieldEtaleRepresentative h U.prop
    exact ⟨MorphismProperty.Over.mk ⊤ g hg, ⟨MorphismProperty.Over.isoMk l hl⟩⟩

/-- Quasi-étale tests over the fixed field, with the structural property
read after saturation. -/
abbrev FixedFieldQuasiEtaleSite :=
  (quasiEtale.inverseImage (sat (K := K))).Over ⊤ X

/-- Include the fixed-field quasi-étale tests with identity coefficient maps. -/
def fixedFieldQuasiEtaleInclusion :
    FixedFieldQuasiEtaleSite X ⥤ VaryingFieldQuasiEtaleSite (withField K X) where
  obj U := MorphismProperty.Over.mk ⊤ (fixedFieldMap U.hom)
    (varyingFieldQuasiEtale_fixedFieldMap U.hom U.prop)
  map f := MorphismProperty.Over.homMk (fixedFieldMap f.left) (by
    change (fixedFieldAnalyticInclusion K).map f.left ≫
      (fixedFieldAnalyticInclusion K).map _ = (fixedFieldAnalyticInclusion K).map _
    rw [← Functor.map_comp, MorphismProperty.Over.w])
  map_id U := MorphismProperty.Over.Hom.ext ((fixedFieldAnalyticInclusion K).map_id U.left)
  map_comp f g :=
    MorphismProperty.Over.Hom.ext ((fixedFieldAnalyticInclusion K).map_comp f.left g.left)

instance : (fixedFieldQuasiEtaleInclusion X).Faithful where
  map_injective h := MorphismProperty.Over.Hom.ext
    ((fixedFieldAnalyticInclusion K).map_injective (congrArg (·.left) h))

instance : (fixedFieldQuasiEtaleInclusion X).Full where
  map_surjective {U V} f := by
    let F := fixedFieldAnalyticInclusion K
    have hf := congrArg fieldMap (MorphismProperty.Over.w f)
    rw [fieldMap_comp] at hf
    change 𝟙 K ≫ fieldMap f.left = 𝟙 K at hf
    rw [Category.id_comp] at hf
    let g := toFixedFieldMap f.left hf
    have hg : F.map g = f.left := fixedFieldAnalyticInclusion_map_toFixedFieldMap _ _
    refine ⟨MorphismProperty.Over.homMk g ?_, MorphismProperty.Over.Hom.ext hg⟩
    apply F.map_injective
    rw [Functor.map_comp, hg]
    exact MorphismProperty.Over.w f

/-- A normalized varying-field quasi-étale arrow gives a representative in
the fixed-field quasi-étale site. -/
theorem fixedFieldQuasiEtaleInclusion_essSurj
    (h : GroundFieldExtensionEtaleStatement.{u, u, max u v}) :
    (fixedFieldQuasiEtaleInclusion X).EssSurj where
  mem_essImage U := by
    obtain ⟨V, g, l, hg, hl⟩ := exists_fixedFieldQuasiEtaleRepresentative h U.prop
    exact ⟨MorphismProperty.Over.mk ⊤ g hg, ⟨MorphismProperty.Over.isoMk l hl⟩⟩

/-- The varying-field inclusion retains the underlying topological spaces
and all maps of quasi-étale tests. -/
theorem fixedFieldQuasiEtaleInclusion_spaces :
    fixedFieldQuasiEtaleInclusion X ⋙ varyingFieldQuasiEtaleSpaces (withField K X) =
      fixedFieldSiteSpaces X (quasiEtale.inverseImage (sat (K := K))) := by
  fapply CategoryTheory.Functor.ext
  · intro U
    rfl
  · intro U V f
    simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact underlyingSpaceFunctor_map_fixedFieldAnalyticInclusion f.left

end Langlands.Analytic.SpaceOverField
