import Langlands.Geometry.Analytic.AffinoidTestSectionValues
import Langlands.Geometry.Analytic.StrongDomainEmbeddingComposition
import Langlands.Geometry.Analytic.StrongDomainImageRecognition

/-! # Factoring saturated chart tests through original target charts

For a compatible strong map `f` from a presentation `B` over `L` to the
scalar extension along `e : K ⟶ L` of a presentation `A` over `K`, the
chart test of `B` at a saturated chart factors, over the varying-field
arrow defined by `e` and `f`, through the chart test of `A` at an original
chart. -/

noncomputable section

open CategoryTheory Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic.SpaceOverField.AffinoidTestSections

open CompleteUltrametricField SemilinearAffinoidProbe
open CompatibleAtlasPresentation (localizationFunctor localizedSaturationFunctor saturationFunctor)
open AffinoidAtlasPresentation.GroundFieldExtension
  (compatibleMap_isDomainEmbedding compatibleMap_range_domainEmbedding)
open AffinoidAtlasPresentation.GroundFieldExtension.CompleteField (compatibleExtend)

variable {K L : CompleteUltrametricField.{u}}

private abbrev sat (A : K.CompatibleCategory.{u, v}) :
    SaturatedAtlasPresentation.{u, max u v, max u v} K := saturationFunctor.obj A

private abbrev ambient (A : K.CompatibleCategory.{u, v}) : SpaceOverField.{u, v} :=
  withField K (localizationFunctor.obj A)

private theorem isDomainEmbedding_saturatedChartStrongInclusion
    (A : K.CompatibleCategory.{u, v}) (i : (sat A).presentation.atlas.Index) :
    (saturatedChartStrongInclusion A i).toStrongHom.IsDomainEmbedding := by
  let S := sat A
  let D := S.domain (S.chartDomain i)
  let T := SaturatedAtlasPresentation.ofSaturation D.presentation
  let b := D.saturationIso.hom
  let j := S.domainInclusion (S.chartDomain i)
  have hb := SaturatedAtlasPresentation.isQuasiIso_of_isIso b
  have he : b.IsDomainEmbedding := ⟨hb.1.isEmbedding, hb.2⟩
  have hj := he.saturatedComp (S.domainInclusion_isDomainEmbedding (S.chartDomain i))
    T.hasAllLocalDomains D.hasAllLocalDomains
  exact hj.originalRestriction

private theorem range_saturatedChartStrongInclusion
    (A : K.CompatibleCategory.{u, v}) (i : (sat A).presentation.atlas.Index) :
    range (saturatedChartStrongInclusion A i).baseMap =
      range ((sat A).presentation.atlas.chart i) := by
  change range (Subtype.val : ((sat A).chartDomain i).carrier → A.presentation.space) = _
  exact Subtype.range_coe

private theorem exists_localizedStrongDomainLift
    {A B C : L.CompatibleCategory.{u, v}} (f : C ⟶ B) (j : A ⟶ B)
    (hj : j.toStrongHom.IsDomainEmbedding) (h : range f.baseMap ⊆ range j.baseMap) :
    ∃ g : localizationFunctor.obj C ⟶ localizationFunctor.obj A,
      g ≫ localizationFunctor.map j = localizationFunctor.map f := by
  let R := localizedSaturationFunctor (K := L.carrier)
  let Q := SaturatedAtlasPresentation.localizationFunctor (K := L.carrier)
  let j' : sat A ⟶ sat B := j.saturationExtension
  let f' : sat C ⟶ sat B := f.saturationExtension
  let hj' : j'.IsDomainEmbedding := hj.saturationExtension j.coherent
  let D := SaturatedAtlasPresentation.strongDomainImage j' hj'
  let b := SaturatedAtlasPresentation.strongDomainImageIso j' hj'
  have hm (x : SaturatedAtlasPresentation.localizedSpaceFunctor.obj (Q.obj (sat C))) :
      SaturatedAtlasPresentation.localizedSpaceFunctor.map (Q.map f') x ∈ D.carrier := by
    rw [SaturatedAtlasPresentation.localizedSpaceFunctor_map]
    exact h (mem_range_self x)
  obtain ⟨g, hg⟩ := SaturatedAtlasPresentation.exists_localizedDomainLift D (Q.map f') hm
  refine ⟨R.preimage (g ≫ b.inv), R.map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_preimage,
    CompatibleAtlasPresentation.localizedSaturationFunctor_map,
    CompatibleAtlasPresentation.localizedSaturationFunctor_map]
  change (g ≫ b.inv) ≫ Q.map j' = Q.map f'
  rw [← SaturatedAtlasPresentation.strongDomainImageIso_hom_inclusion j' hj',
    Category.assoc, Iso.inv_hom_id_assoc]
  exact hg

variable (A : K.CompatibleCategory.{u, v}) {B : L.CompatibleCategory.{u, v}}
  (e : K ⟶ L) (f : B ⟶ (compatibleExtend.{u, v} e).obj A)

private theorem range_extendedOriginalChartInclusion (j : A.presentation.atlas.Index) :
    range ((compatibleExtend.{u, v} e).map (saturatedChartStrongInclusion A
      (A.presentation.atlas.originalSaturatedIndex j))).baseMap =
      range (((compatibleExtend.{u, v} e).obj A).presentation.atlas.chart j) := by
  let := e.normedAlgebra
  let q := saturatedChartStrongInclusion A (A.presentation.atlas.originalSaturatedIndex j)
  have hq := isDomainEmbedding_saturatedChartStrongInclusion A (A.presentation.atlas.originalSaturatedIndex j)
  rw [show range ((compatibleExtend.{u, v} e).map q).baseMap = _ from
    compatibleMap_range_domainEmbedding K L q hq, range_saturatedChartStrongInclusion]
  change _ ⁻¹' range (A.presentation.atlas.saturatedAtlas.chart
    (A.presentation.atlas.originalSaturatedIndex j)) = _
  rw [A.presentation.atlas.saturatedAtlas_original_range]
  exact (IndexedAffinoidAtlas.GroundFieldExtension.range_chart K L A.presentation.atlas j).symm

set_option maxHeartbeats 800000 in
/-- For a saturated chart `i` of `B`, a chosen original chart `j` of `A` and
a chosen arrow from the space of the chart test of `B` at `i` to the space
of the chart test of `A` at the saturated index of `j`, compatible with the
test arrows and with `homMk e (Q.map f)` from the ambient object of `B` to
that of `A`. -/
def factorChartTestThroughOriginal (i : (sat B).presentation.atlas.Index) :
    Σ j : A.presentation.atlas.Index,
      {g : (saturatedChartTest B i).presentation.overField ⟶
          (saturatedChartTest A (A.presentation.atlas.originalSaturatedIndex j)).presentation.overField //
        g ≫ (saturatedChartTest A (A.presentation.atlas.originalSaturatedIndex j)).map =
          (saturatedChartTest B i).map ≫
            homMk (X := ambient A) (Y := ambient B) e (localizationFunctor.map f)} := by
  let k := (B.presentation.atlas.saturatedRepresentative i).index
  let p := saturatedChartStrongInclusion B i
  apply Classical.choice
  obtain ⟨j, hj⟩ := f.target_exists k
  let t := A.presentation.atlas.originalSaturatedIndex j
  let q := saturatedChartStrongInclusion A t
  let qL := (compatibleExtend.{u, v} e).map q
  let := e.normedAlgebra
  have hqL : qL.toStrongHom.IsDomainEmbedding :=
    compatibleMap_isDomainEmbedding K L q (isDomainEmbedding_saturatedChartStrongInclusion A t)
  have hp : range p.baseMap ⊆ range (B.presentation.atlas.chart k) := by
    rw [range_saturatedChartStrongInclusion B i]
    change range (B.presentation.atlas.saturatedAtlas.chart i) ⊆ _
    rw [← B.presentation.atlas.saturatedAtlas_original_range k]
    exact AffinoidAtlasPresentation.StrongHom.saturated_chart_subset_parent (A := B.presentation) i
  have h : range (p ≫ f).baseMap ⊆ range qL.baseMap := by
    rw [range_extendedOriginalChartInclusion A e j]
    rintro _ ⟨x, rfl⟩
    exact hj ⟨p.baseMap x, hp (mem_range_self x), rfl⟩
  obtain ⟨g, hg⟩ := exists_localizedStrongDomainLift (p ≫ f) qL hqL h
  refine ⟨⟨j, homMk e g, ?_⟩⟩
  change homMk e g ≫ (fixedFieldAnalyticInclusion K).map (saturatedChartProbe A t).inclusion =
    (fixedFieldAnalyticInclusion L).map (saturatedChartProbe B i).inclusion ≫
      homMk e (localizationFunctor.map f)
  rw [← localizationFunctor_map_saturatedChartStrongInclusion A t,
    ← localizationFunctor_map_saturatedChartStrongInclusion B i]
  have hg' : g ≫ (localizedExtend.{u, v} e).map (localizationFunctor.map q) =
      localizationFunctor.map p ≫ localizationFunctor.map f := by
    rw [localizedExtend_map, ← Functor.map_comp]
    exact hg
  exact (homMk_comp_fixedField.{u, v} e g (localizationFunctor.map q)).trans
    ((congrArg (homMk (X := ambient A) (Y := (saturatedChartTest B i).presentation.overField) e)
      hg').trans
      (fixedField_comp_homMk.{u, v} e (B := localizationFunctor.obj A)
        (localizationFunctor.map p) (localizationFunctor.map f)).symm)

end Langlands.Analytic.SpaceOverField.AffinoidTestSections
