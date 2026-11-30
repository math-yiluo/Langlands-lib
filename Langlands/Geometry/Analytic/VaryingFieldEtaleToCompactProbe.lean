import Langlands.Geometry.Analytic.CompactProbeEtaleContinuity
import Langlands.Geometry.Analytic.FixedFieldSiteCoveringComparison

/-! # Étale continuity for varying-field compact probes -/

noncomputable section

open CategoryTheory
open Langlands.Analytic.CompatibleAtlasPresentation (localizedSaturationFunctor)
open Langlands.Analytic.SaturatedAtlasPresentation
  (CompactProbeEtaleContinuityStatement GroundFieldExtensionEtaleStatement
    EtaleSite QuasiEtaleCompStatement compactProbeEtaleContinuity_of_comp
    compactProbeQuasiEtaleTopology etale etale_le_quasiEtale etaleTopology quasiEtale)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic.SpaceOverField

section Equivalences

variable {A C D : Type*} [Category* A] [Category* C] [Category* D]

private theorem isContinuous_of_comp_right_equivalence (e : C ≌ D) (f : A ⥤ C)
    (I : GrothendieckTopology A) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [e.functor.IsDenseSubsite J K] [(f ⋙ e.functor).IsContinuous I K] :
    f.IsContinuous I J := by
  let _ := denseSubsite_inverse_of_equivalence e J K
  exact Functor.isContinuous_comp'
    (Functor.associator f e.functor e.inverse ≪≫
      Functor.isoWhiskerLeft f e.unitIso.symm ≪≫ Functor.rightUnitor f) I K J

private theorem isContinuous_of_comp_left_equivalence (e : C ≌ D) (f : D ⥤ A)
    (I : GrothendieckTopology A) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [e.functor.IsDenseSubsite J K] [(e.functor ⋙ f).IsContinuous J I] :
    f.IsContinuous K I := by
  let _ := denseSubsite_inverse_of_equivalence e J K
  exact Functor.isContinuous_comp'
    ((Functor.associator e.inverse e.functor f).symm ≪≫
      Functor.isoWhiskerRight e.counitIso f ≪≫ Functor.leftUnitor f) K J I

end Equivalences

variable {K : CompleteUltrametricField.{u}} (X : K.CompatibleAnalyticCategory.{u, v})

private abbrev saturatedBase :=
  (localizedSaturationFunctor (K := K.carrier)).obj X

/-- Include the fixed-field étale tests into the fixed-field quasi-étale tests. -/
abbrev fixedFieldEtaleToQuasiEtale : FixedFieldEtaleSite X ⥤ FixedFieldQuasiEtaleSite X :=
  MorphismProperty.Over.changeProp X (fun _ _ _ h => etale_le_quasiEtale _ h) le_rfl

private theorem fixedFieldEtaleToQuasiEtale_comp_saturation :
    fixedFieldEtaleToQuasiEtale X ⋙ fixedFieldSaturationOver X quasiEtale =
      fixedFieldSaturationOver X etale ⋙ EtaleSite.toQuasiEtaleSite (saturatedBase X) := by
  fapply CategoryTheory.Functor.ext
  · intro U
    rfl
  · intro U V f
    simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
    apply MorphismProperty.Over.Hom.ext
    rfl

private theorem fixedFieldEtaleToQuasiEtale_comp_varyingField :
    fixedFieldEtaleToQuasiEtale X ⋙ fixedFieldQuasiEtaleInclusion X =
      fixedFieldEtaleInclusion X ⋙ VaryingFieldEtaleSite.toQuasiEtaleSite (withField K X) := by
  fapply CategoryTheory.Functor.ext
  · intro U
    rfl
  · intro U V f
    simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
    apply MorphismProperty.Over.Hom.ext
    rfl

/-- Pulling back a quasi-étale sheaf along the small étale inclusion over
the fixed field gives a sheaf under the saturated-site comparison. -/
theorem fixedFieldEtaleToQuasiEtale_isContinuous
    (hμ : CompactProbeEtaleContinuityStatement.{u, max u v} (K := K.carrier)) :
    (fixedFieldEtaleToQuasiEtale X).IsContinuous
      (fixedFieldEtaleTopology X) (fixedFieldCompactProbeTopology X) := by
  let _ := fixedFieldSaturationEtale_isDenseSubsite X
  let _ : (fixedFieldSaturationOver X quasiEtale).IsEquivalence := {}
  let _ := hμ (saturatedBase X)
  let e := (fixedFieldSaturationOver X quasiEtale).asEquivalence
  let _ : e.functor.IsDenseSubsite (fixedFieldCompactProbeTopology X)
      (compactProbeQuasiEtaleTopology (saturatedBase X)) :=
    fixedFieldSaturationQuasiEtale_isDenseSubsite X
  let _ : (fixedFieldEtaleToQuasiEtale X ⋙ e.functor).IsContinuous
      (fixedFieldEtaleTopology X) (compactProbeQuasiEtaleTopology (saturatedBase X)) := by
    rw [show e.functor = fixedFieldSaturationOver X quasiEtale from rfl,
      fixedFieldEtaleToQuasiEtale_comp_saturation]
    exact Functor.isContinuous_comp _ _ _ (etaleTopology (saturatedBase X)) _
  exact isContinuous_of_comp_right_equivalence e (fixedFieldEtaleToQuasiEtale X)
    (fixedFieldEtaleTopology X) (fixedFieldCompactProbeTopology X)
    (compactProbeQuasiEtaleTopology (saturatedBase X))

/-- A quasi-étale sheaf for the compact-probe topology on the varying-field
tests restricts to a sheaf for the jointly surjective étale topology. -/
def VaryingFieldEtaleToCompactProbeContinuityStatement (Y : SpaceOverField.{u, v}) : Prop :=
  (VaryingFieldEtaleSite.toQuasiEtaleSite Y).IsContinuous
    (varyingFieldEtaleTopology Y) (varyingFieldQuasiEtaleTopology Y)

/-- Transfer the ordinary change of site from the saturated analytic
fibre to the varying-field tests. -/
theorem varyingFieldEtaleToCompactProbeContinuity_of_fixedField
    (Y : SpaceOverField.{u, v}) (h : GroundFieldExtensionEtaleStatement.{u, u, max u v})
    (hμ : CompactProbeEtaleContinuityStatement.{u, max u v} (K := Y.field.carrier)) :
    VaryingFieldEtaleToCompactProbeContinuityStatement Y := by
  let _ := fixedFieldEtaleInclusion_essSurj Y.space h
  let _ := fixedFieldQuasiEtaleInclusion_isDenseSubsite Y.space h
  let _ := fixedFieldEtaleToQuasiEtale_isContinuous Y.space hμ
  let _ : (fixedFieldEtaleInclusion Y.space).IsEquivalence := {}
  let e := (fixedFieldEtaleInclusion Y.space).asEquivalence
  let _ : e.functor.IsDenseSubsite (fixedFieldEtaleTopology Y.space)
      (varyingFieldEtaleTopology Y) :=
    fixedFieldEtaleInclusion_isDenseSubsite Y.space h
  let i := VaryingFieldEtaleSite.toQuasiEtaleSite Y
  let _ : (e.functor ⋙ i).IsContinuous (fixedFieldEtaleTopology Y.space)
      (varyingFieldQuasiEtaleTopology Y) := by
    change (fixedFieldEtaleInclusion Y.space ⋙
      VaryingFieldEtaleSite.toQuasiEtaleSite (withField Y.field Y.space)).IsContinuous _ _
    rw [← fixedFieldEtaleToQuasiEtale_comp_varyingField]
    exact Functor.isContinuous_comp _ _ _ (fixedFieldCompactProbeTopology Y.space) _
  exact isContinuous_of_comp_left_equivalence e i (varyingFieldQuasiEtaleTopology Y)
    (fixedFieldEtaleTopology Y.space) (varyingFieldEtaleTopology Y)

/-- Scalar-extension stability and quasi-étale composition imply continuity
of the varying-field change of site. -/
theorem varyingFieldEtaleToCompactProbeContinuity_of_comp
    (Y : SpaceOverField.{u, v}) (h : GroundFieldExtensionEtaleStatement.{u, u, max u v})
    (hcomp : QuasiEtaleCompStatement.{u, max u v} Y.field.carrier) :
    VaryingFieldEtaleToCompactProbeContinuityStatement Y :=
  varyingFieldEtaleToCompactProbeContinuity_of_fixedField Y h
    (compactProbeEtaleContinuity_of_comp hcomp)

end Langlands.Analytic.SpaceOverField
