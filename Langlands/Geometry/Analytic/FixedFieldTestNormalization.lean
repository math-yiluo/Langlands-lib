import Langlands.Geometry.Analytic.CompatibleGroundFieldExtensionProperties
import Langlands.Geometry.Analytic.FixedFieldNormalization
import Langlands.Geometry.Analytic.GroundFieldChangingQuasiEtaleSite
import Langlands.Geometry.Analytic.GroundFieldExtensionEquivariantFunctor

/-! # Normalizing varying-field étale and quasi-étale tests -/

noncomputable section

open CategoryTheory Opposite
open Langlands.Analytic.CompatibleAtlasPresentation (localizedSaturationFunctor)
open Langlands.Analytic.SaturatedAtlasPresentation
  (GroundFieldExtensionEtaleStatement etale quasiEtale)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

universe u v

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField

variable {K : CompleteUltrametricField.{u}} {A B : K.CompatibleAnalyticCategory.{u, v}}
variable {Y X : SpaceOverField.{u, v}} {f : Y ⟶ X}

/-- Transport a fixed-field representative of `f` into the analytic fibre
of its target by extending along the inverse right component on fields. -/
theorem exists_fixedFieldRepresentative (g : A ⟶ B)
    (s : Arrow.mk (fixedFieldMap g) ≅ Arrow.mk f) :
    ∃ (e : K ⟶ X.field) (_ : IsIso e) (r : (localizedExtend e).obj B ≅ X.space)
        (l : withField X.field ((localizedExtend e).obj A) ≅ Y),
      l.hom ≫ f = fixedFieldMap ((localizedExtend e).map g ≫ r.hom) := by
  let t : withField K B ≅ X := Arrow.rightFunc.mapIso s
  let a : withField K A ≅ Y := Arrow.leftFunc.mapIso s
  let e : K ⟶ X.field := fieldMap t.inv
  let _ : IsIso e := inferInstanceAs (IsIso ((fieldProjection.map t.inv).unop))
  let θ : withField X.field ((localizedExtend e).obj B) ≅ X :=
    scalarExtensionIso (withField K B) e ≪≫ t
  have hθ : fieldMap θ.hom = 𝟙 X.field := by
    change fieldMap ((scalarExtensionIso (withField K B) e).hom ≫ t.hom) = _
    rw [fieldMap_comp, fieldMap_scalarExtensionIso_hom]
    change fieldMap t.hom ≫ fieldMap t.inv = _
    rw [← fieldMap_comp, t.inv_hom_id]
    rfl
  let r := toFixedFieldIso θ hθ
  let l := scalarExtensionIso (withField K A) e ≪≫ a
  refine ⟨e, inferInstance, r, l, ?_⟩
  have hs : a.hom ≫ f = fixedFieldMap g ≫ t.hom := s.hom.w
  change ((scalarExtensionIso (withField K A) e).hom ≫ a.hom) ≫ f =
    (fixedFieldAnalyticInclusion X.field).map ((localizedExtend e).map g ≫ r.hom)
  rw [Functor.map_comp, fixedFieldAnalyticInclusion_map_toFixedFieldIso_hom]
  change (scalarExtensionArrow (withField K A) e ≫ a.hom) ≫ f =
    (scalarExtendedFunctor e).map g ≫ scalarExtensionArrow (withField K B) e ≫ t.hom
  simp only [Category.assoc, hs, scalarExtendedFunctor_projection_assoc]
  rfl

/-- A varying-field étale test admits an étale representative in the
target's analytic fibre if scalar extension preserves étaleness. -/
theorem exists_fixedFieldEtaleRepresentative
    (h : GroundFieldExtensionEtaleStatement.{u, u, max u v}) (hf : varyingFieldEtale f) :
    ∃ (V : X.field.CompatibleAnalyticCategory.{u, v}) (g : V ⟶ X.space)
        (l : withField X.field V ≅ Y),
      etale ((localizedSaturationFunctor (K := X.field.carrier)).map g) ∧
        l.hom ≫ f = fixedFieldMap g := by
  obtain ⟨K, A, B, g, hg, ⟨s⟩⟩ := hf
  obtain ⟨e, _, r, l, hl⟩ := exists_fixedFieldRepresentative g s
  refine ⟨_, _, l, ?_, hl⟩
  rw [Functor.map_comp]
  exact MorphismProperty.RespectsIso.postcomp etale _ _
    ((localizedExtend_etale_quasiEtale e h g).1 hg)

/-- A varying-field quasi-étale test admits a quasi-étale representative in
the target's analytic fibre if scalar extension preserves quasi-étaleness. -/
theorem exists_fixedFieldQuasiEtaleRepresentative
    (h : GroundFieldExtensionEtaleStatement.{u, u, max u v}) (hf : varyingFieldQuasiEtale f) :
    ∃ (V : X.field.CompatibleAnalyticCategory.{u, v}) (g : V ⟶ X.space)
        (l : withField X.field V ≅ Y),
      quasiEtale ((localizedSaturationFunctor (K := X.field.carrier)).map g) ∧
        l.hom ≫ f = fixedFieldMap g := by
  obtain ⟨K, A, B, g, hg, ⟨s⟩⟩ := hf
  obtain ⟨e, _, r, l, hl⟩ := exists_fixedFieldRepresentative g s
  refine ⟨_, _, l, ?_, hl⟩
  rw [Functor.map_comp]
  exact MorphismProperty.RespectsIso.postcomp quasiEtale _ _
    ((localizedExtend_etale_quasiEtale e h g).2 hg)

end Langlands.Analytic.SpaceOverField
