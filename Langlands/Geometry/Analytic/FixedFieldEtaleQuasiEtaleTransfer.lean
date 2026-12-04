import Langlands.Geometry.Analytic.VaryingFieldQuasiEtalePostcompose
import Langlands.Geometry.Analytic.FixedFieldTestNormalization
import Langlands.Geometry.Analytic.LocalizedQuasiEtaleLocality
import Langlands.Geometry.Analytic.QuasiEtaleHausdorffOverMorphismProof
import Langlands.Geometry.Analytic.CoefficientSemilinearEtaleContinuity

/-!
# Quasi-étale transfer along étale maps over a fixed field

An étale map `φ : A ⟶ B` of analytic spaces over a fixed field `K`, with Hausdorff
source, satisfies `QuasiEtaleTransfer` as an arrow of spaces over varying fields,
provided change of ground field along a normed-algebra extension of complete ultrametric
fields preserves étale and quasi-étale arrows (`GroundFieldExtensionEtaleStatement`). The
same then holds for its scalar extension along an isometric embedding of fields, and for
the image of an étale arrow under `coefficientSemilinearExtension`. Separately, the
underlying arrow of any map of semilinear `G`-spaces commutes with the actions
(`SemilinearGSpace.forget_map_comm`).
-/

noncomputable section

open CategoryTheory
open Langlands.Analytic.CompatibleAtlasPresentation (localizedSaturationFunctor)
open Langlands.Analytic.SaturatedAtlasPresentation
  (GroundFieldExtensionEtaleStatement etale quasiEtale etale_le_quasiEtale
    quasiEtale_comp_of_etale quasiEtale_of_comp_of_t2Space)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v z

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField

variable {K : CompleteUltrametricField.{u}}

private theorem t2Space_saturation (A : K.CompatibleAnalyticCategory.{u, v})
    (hA : T2Space (K.underlyingSpace.obj A)) :
    T2Space (SaturatedAtlasPresentation.localizedSpaceFunctor.obj
      ((localizedSaturationFunctor (K := K.carrier)).obj A)) := by
  have hs := Functor.congr_obj
    (CompatibleAtlasPresentation.localizedSaturationFunctor_spaceFunctor (K := K.carrier)) A
  change T2Space ((localizedSaturationFunctor ⋙
    SaturatedAtlasPresentation.localizedSpaceFunctor).obj A)
  rw [hs]
  exact hA

/-- An étale map over a fixed field with Hausdorff source transfers quasi-étale test
arrows: postcomposition with it preserves varying-field quasi-étale arrows (a
quasi-étale map followed by an étale one is quasi-étale), and an arrow into its source
is quasi-étale once its composite is (Berkovich 1994, Lemma 3.1(ii), for a Hausdorff
middle object). Test arrows are first normalized into the analytic fibre over `K`. -/
theorem quasiEtaleTransfer_fixedFieldMap
    (hE : GroundFieldExtensionEtaleStatement.{u, u, max u v})
    {A B : K.CompatibleAnalyticCategory.{u, v}} (φ : A ⟶ B)
    (hφ : etale ((localizedSaturationFunctor (K := K.carrier)).map φ))
    (hA : T2Space (K.underlyingSpace.obj A)) :
    QuasiEtaleTransfer (fixedFieldMap φ) where
  comp W a ha := by
    obtain ⟨V, g, l, hg, hl⟩ := exists_fixedFieldQuasiEtaleRepresentative hE ha
    have hgφ : varyingFieldQuasiEtale (fixedFieldMap (g ≫ φ)) :=
      varyingFieldQuasiEtale_fixedFieldMap _ (by
        rw [Functor.map_comp]
        exact quasiEtale_comp_of_etale hg hφ)
    have hcomp : fixedFieldMap (g ≫ φ) = fixedFieldMap g ≫ fixedFieldMap φ :=
      (fixedFieldAnalyticInclusion K).map_comp g φ
    have h : a ≫ fixedFieldMap φ = l.inv ≫ fixedFieldMap (g ≫ φ) := by
      rw [hcomp, ← hl, Category.assoc, Iso.inv_hom_id_assoc]
    rw [h]
    exact MorphismProperty.RespectsIso.precomp varyingFieldQuasiEtale l.inv _ hgφ
  cancel W a ha := by
    obtain ⟨V, g, l, hg, hl⟩ := exists_fixedFieldQuasiEtaleRepresentative hE ha
    have hl' : (l.hom ≫ a) ≫ fixedFieldMap φ = fixedFieldMap g :=
      (Category.assoc _ _ _).trans hl
    have hfield : fieldMap (l.hom ≫ a) = 𝟙 K := by
      have h := congrArg fieldMap hl'
      rw [fieldMap_comp] at h
      change 𝟙 K ≫ fieldMap (l.hom ≫ a) = 𝟙 K at h
      exact (Category.id_comp _).symm.trans h
    let c : V ⟶ A := toFixedFieldMap (l.hom ≫ a) hfield
    have hc : fixedFieldMap c = l.hom ≫ a :=
      fixedFieldAnalyticInclusion_map_toFixedFieldMap (l.hom ≫ a) hfield
    have hcg : c ≫ φ = g := (fixedFieldAnalyticInclusion K).map_injective (by
      rw [Functor.map_comp]
      change fixedFieldMap c ≫ fixedFieldMap φ = fixedFieldMap g
      rw [hc, hl'])
    have := t2Space_saturation A hA
    have hcq : quasiEtale ((localizedSaturationFunctor (K := K.carrier)).map c) :=
      quasiEtale_of_comp_of_t2Space (etale_le_quasiEtale _ hφ)
        (by rw [← Functor.map_comp, hcg]; exact hg)
    have h : a = l.inv ≫ fixedFieldMap c := by
      rw [hc, Iso.inv_hom_id_assoc]
    rw [h]
    exact MorphismProperty.RespectsIso.precomp varyingFieldQuasiEtale l.inv _
      (varyingFieldQuasiEtale_fixedFieldMap c hcq)

variable {L : CompleteUltrametricField.{u}} (e : K ⟶ L)

/-- The scalar extension of an étale map with Hausdorff source transfers
quasi-étale test arrows. -/
theorem quasiEtaleTransfer_scalarExtendedFunctor_map
    (hE : GroundFieldExtensionEtaleStatement.{u, u, max u v})
    {A B : K.CompatibleAnalyticCategory.{u, v}} (φ : A ⟶ B)
    (hφ : etale ((localizedSaturationFunctor (K := K.carrier)).map φ))
    (hA : T2Space (K.underlyingSpace.obj A)) :
    QuasiEtaleTransfer ((scalarExtendedFunctor e).map φ) :=
  quasiEtaleTransfer_fixedFieldMap hE ((localizedExtend e).map φ)
    ((localizedExtend_etale_quasiEtale e hE φ).1 hφ) (t2Space_scalarExtendedSpace e A hA)

variable (hc : CoefficientActionContinuityStatement.{u, v, z})
  (G : Type z) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (φ : G →* CoefficientAutomorphisms e)
  (hφ : ∀ a : L, Continuous fun g : G => coefficientFieldMap (φ g) a)

/-- The coefficient-equivariant scalar extension of an étale arrow between Hausdorff
spaces over `K` transfers quasi-étale test arrows. -/
theorem quasiEtaleTransfer_coefficientSemilinearExtension_map
    (hE : GroundFieldExtensionEtaleStatement.{u, u, max u v})
    {X' X : (fixedFieldHausdorffProperty.{u, v} K).FullSubcategory} (t : X' ⟶ X)
    (ht : etale ((localizedSaturationFunctor (K := K.carrier)).map t.hom)) :
    QuasiEtaleTransfer
      (SemilinearGSpace.forget.map ((coefficientSemilinearExtension e hc G φ hφ).map t)) :=
  quasiEtaleTransfer_scalarExtendedFunctor_map e hE t.hom ht X'.property

omit [IsTopologicalGroup G] in
/-- The underlying arrow of a map of semilinear `G`-spaces intertwines the actions. -/
theorem SemilinearGSpace.forget_map_comm {P Q : SemilinearGSpace.{u, v} G} (f : P ⟶ Q)
    (g : G) :
    (P.obj.ρAut g).asIso.hom ≫ SemilinearGSpace.forget.map f =
      SemilinearGSpace.forget.map f ≫ (Q.obj.ρAut g).asIso.hom :=
  f.hom.comm g

end Langlands.Analytic.SpaceOverField
