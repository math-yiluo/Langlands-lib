import Langlands.Geometry.Analytic.GroundFieldDisjointUnion
import Langlands.Geometry.Analytic.LocalizedChartCoverTransport
import Langlands.Geometry.Analytic.LocalizedSigmaChartTransport
import Langlands.Geometry.Analytic.SemilinearSaturatedProbeCover

/-! # Component probes covering an affinoid probe of an analytic disjoint union -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v z

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField
open CompatibleAtlasPresentation (localizationFunctor localizedObjectEquiv localizedSaturationFunctor
  saturationFunctor)
open SemilinearAffinoidProbe

variable {K : CompleteUltrametricField.{u}} {J : Type z}
  (A : J → K.CompatibleAnalyticCategory.{u, max z v})

local notation "Q" => localizationFunctor (K := K.carrier)

/-- An affinoid probe in the disjoint union identified over the sum with
an actual probe in a specified component. -/
structure UnionProbePiece (U : SemilinearAffinoidProbe (fixedFieldUnion.{u, v, z} A)) where
  label : J
  probe : SemilinearAffinoidProbe (withField.{u, max z v} K (A label))
  comparison : withField.{u, max z v} K ((Q).obj U.atlas) ≅
    withField.{u, max z v} K ((Q).obj probe.atlas)
  comparison_comm : comparison.hom ≫ probe.arrow ≫ fixedFieldUnionInclusion.{u, v, z} A label =
    U.arrow

/-- A finite covering family of actual probes, with their component
realizations and complete analytic inclusion squares. -/
structure UnionProbeCover (U : SemilinearAffinoidProbe (fixedFieldUnion.{u, v, z} A)) where
  size : ℕ
  cover : Cover.{u, max z v, 0} U (Fin size)
  piece : ∀ i, UnionProbePiece.{u, v, z} A (cover.obj i)

private abbrev unionPresentation : K.CompatibleCategory.{u, max z v} :=
  (localizedObjectEquiv (K := K.carrier)).symm (fixedFieldCofan.{u, v, z} A).pt

private abbrev componentPresentation (j : J) : K.CompatibleCategory.{u, max z v} :=
  (localizedObjectEquiv (K := K.carrier)).symm (A j)

private abbrev saturatedComponents (j : J) :=
  saturationFunctor.obj (componentPresentation.{u, v, z} A j)

private abbrev unionIso :
    SaturatedAtlasPresentation.localizationFunctor.obj
      (saturationFunctor.obj (unionPresentation.{u, v, z} A)) ≅
      SaturatedAtlasPresentation.localizationFunctor.obj
        (SaturatedAtlasPresentation.sigmaPresentation.{u, max u z v, z}
          (saturatedComponents.{u, v, z} A)) :=
  fixedFieldCofanIso.{u, v, z} A

set_option maxHeartbeats 600000 in
private def unionChartProbeCover
    (i : (saturationFunctor.obj (unionPresentation.{u, v, z} A)).presentation.atlas.Index) :
    UnionProbeCover.{u, v, z} A (saturatedChartProbe (unionPresentation.{u, v, z} A) i) := by
  let F := fixedFieldAnalyticInclusion.{u, max z v} K
  let E := localizedSaturationFunctor.{u, max u z v, max u z v} (K := K.carrier)
  let C := SaturatedAtlasPresentation.localizedChartCover (unionIso.{u, v, z} A) i
  let B := saturatedChartCover (unionPresentation.{u, v, z} A) C.source C.source_subset C.covers
  refine ⟨C.size, B, fun k => ?_⟩
  let part := SaturatedAtlasPresentation.sigmaChartComponent.{u, max u z v, z}
    (saturatedComponents.{u, v, z} A) (C.target k)
  let U := B.obj k
  let V := saturatedChartProbe (componentPresentation.{u, v, z} A part.label) part.chart
  let eU := saturatedChartProbeComparison (unionPresentation.{u, v, z} A) (C.source k)
  let eV := saturatedChartProbeComparison (componentPresentation.{u, v, z} A part.label) part.chart
  let h := eU ≪≫ C.comparison k ≪≫ part.comparison ≪≫ eV.symm
  let e : (Q).obj U.atlas ≅ (Q).obj V.atlas := (E).preimageIso h
  refine ⟨part.label, V, (F).mapIso e, ?_⟩
  let j := (fixedFieldCofan.{u, v, z} A).inj part.label
  change (F).map e.hom ≫ (F).map V.inclusion ≫ (F).map j = (F).map U.inclusion
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg (F).map
  apply (E).map_injective
  simp only [Functor.map_comp]
  have he : (E).map e.hom = h.hom := Functor.map_preimage _ _
  have hu : E.map U.inclusion = eU.hom ≫
      (saturationFunctor.obj (unionPresentation.{u, v, z} A)).localizedDomainInclusion
        ((saturationFunctor.obj (unionPresentation.{u, v, z} A)).chartDomain (C.source k)) :=
    (saturatedChartProbeComparison_hom_comp (unionPresentation.{u, v, z} A) (C.source k)).symm
  let T := saturatedComponents.{u, v, z} A part.label
  have hv : E.map V.inclusion = eV.hom ≫ T.localizedDomainInclusion (T.chartDomain part.chart) :=
    (saturatedChartProbeComparison_hom_comp
      (componentPresentation.{u, v, z} A part.label) part.chart).symm
  have hj : E.map j ≫ (unionIso.{u, v, z} A).hom =
      (SaturatedAtlasPresentation.localizedSigmaCofan.{u, max u z v, z} fun c =>
        SaturatedAtlasPresentation.localizationFunctor.obj (saturatedComponents.{u, v, z} A c)).inj
        part.label :=
    map_fixedFieldCofan_inj.{u, v, z} A part.label
  rw [he, hv, hu]
  apply (cancel_mono (unionIso.{u, v, z} A).hom).mp
  simp only [h, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [hj]
  change eU.hom ≫ (C.comparison k).hom ≫
      (part.comparison.hom ≫ _ ≫ _) = _
  rw [part.comparison_comm]
  exact congrArg (fun f => eU.hom ≫ f) (C.comparison_comm k)

/-- Every affinoid probe of the actual fixed-field union admits a finite
cover by probes with realizations in its original components. -/
def fixedFieldUnionProbeCover
    (U : SemilinearAffinoidProbe (fixedFieldUnion.{u, v, z} A)) :
    UnionProbeCover.{u, v, z} A U := by
  apply Classical.choice
  obtain ⟨i, b, hb⟩ := exists_iso_saturatedChartProbe (unionPresentation.{u, v, z} A) U
  let c := unionChartProbeCover.{u, v, z} A i
  let e := (fixedFieldAnalyticInclusion.{u, max z v} K).mapIso b
  let V := saturatedChartProbe (unionPresentation.{u, v, z} A) i
  have he : e.inv ≫ U.arrow = V.arrow := by
    rw [show U.arrow = e.hom ≫ V.arrow from hb.symm,
      Iso.inv_hom_id_assoc]
  exact ⟨⟨c.size, c.cover.transport e.symm he, c.piece⟩⟩

end Langlands.Analytic.SpaceOverField
