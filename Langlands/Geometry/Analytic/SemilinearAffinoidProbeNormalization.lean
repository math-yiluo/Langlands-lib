import Langlands.Geometry.Analytic.SemilinearAffinoidProbeNaturality
import Langlands.Geometry.Analytic.SaturatedEtaleComparison

/-! # Affinoid probes presented by saturated charts -/

noncomputable section

open CategoryTheory Set
open Langlands.Analytic.CompatibleAtlasPresentation
  (localizationFunctor localizedSaturationFunctor saturationFunctor)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic.SpaceOverField.SemilinearAffinoidProbe

open CompleteUltrametricField
open AffinoidAtlasPresentation
open IndexedAffinoidAtlas PresentedAffinoidAlgebra

variable {K : CompleteUltrametricField.{u}} (A : K.CompatibleCategory.{u, v})

local notation "Q" => localizationFunctor (K := K.carrier)
local notation "R" => localizedSaturationFunctor (K := K.carrier)
local notation "S" => (saturationFunctor.obj A)

private abbrev saturatedChartDomain (i : (S).presentation.atlas.Index) :=
  (S).domain ((S).chartDomain i)

/-- The compatible atlas of the actual subspace of a saturated chart. -/
abbrev saturatedChartAtlas (i : (S).presentation.atlas.Index) : K.CompatibleCategory.{u, v} :=
  SaturatedAtlasPresentation.compatibleFunctor.obj (saturatedChartDomain A i)

private def saturatedChartComparison (i : (S).presentation.atlas.Index) :
    (R).obj ((Q).obj (saturatedChartAtlas A i)) ≅
      SaturatedAtlasPresentation.localizationFunctor.obj (saturatedChartDomain A i) :=
  SaturatedAtlasPresentation.localizationFunctor.mapIso (saturatedChartDomain A i).saturationIso

/-- Regard a chart of the saturation of a given atlas as a fixed-field probe.
Its greatest chart retains the original algebra of the saturated chart. -/
def saturatedChartProbe (i : (S).presentation.atlas.Index) :
    SemilinearAffinoidProbe (withField K ((Q).obj A)) := by
  let b := saturatedChartComparison A i
  let j := (S).localizedDomainInclusion ((S).chartDomain i)
  let f : (Q).obj (saturatedChartAtlas A i) ⟶ (Q).obj A := (R).preimage (b.hom ≫ j)
  refine ⟨saturatedChartAtlas A i, (S).presentation.chartTopIndex i,
    (S).presentation.chartTop_contains i, f, ?_⟩
  have hf : (R).map f = b.hom ≫ j := Functor.map_preimage _ _
  rw [hf]
  exact ((S).isAffinoidDomainEmbedding_localizedDomainInclusion i).iso_comp b

theorem saturatedChartProbe_algebra (i : (S).presentation.atlas.Index) :
    (saturatedChartProbe A i).algebra = (S).presentation.atlas.algebra i :=
  rfl

theorem localizedSaturationFunctor_map_saturatedChartProbe_inclusion
    (i : (S).presentation.atlas.Index) :
    (R).map (saturatedChartProbe A i).inclusion =
      (saturatedChartComparison A i).hom ≫ (S).localizedDomainInclusion ((S).chartDomain i) :=
  Functor.map_preimage _ _

private abbrev saturatedChartMap (i : (S).presentation.atlas.Index) :
    SaturatedAtlasPresentation.ofSaturation (saturatedChartAtlas A i).presentation ⟶ (S) :=
  (saturatedChartDomain A i).saturationIso.hom ≫ (S).domainInclusion ((S).chartDomain i)

/-- The normalized probe has an actual compatible inclusion before localization. -/
def saturatedChartStrongInclusion (i : (S).presentation.atlas.Index) :
    (saturatedChartProbe A i).atlas ⟶ A :=
  (saturatedChartMap A i).originalRestriction

theorem localizationFunctor_map_saturatedChartStrongInclusion
    (i : (S).presentation.atlas.Index) :
    (Q).map (saturatedChartStrongInclusion A i) = (saturatedChartProbe A i).inclusion := by
  apply (R).map_injective
  rw [CompatibleAtlasPresentation.localizedSaturationFunctor_map,
    localizedSaturationFunctor_map_saturatedChartProbe_inclusion]
  change SaturatedAtlasPresentation.localizationFunctor.map
    (saturatedChartMap A i).originalRestriction.saturationExtension =
    SaturatedAtlasPresentation.localizationFunctor.map
      (saturatedChartDomain A i).saturationIso.hom ≫
        SaturatedAtlasPresentation.localizationFunctor.map ((S).domainInclusion ((S).chartDomain i))
  rw [StrongHom.saturationExtension_originalRestriction, Functor.map_comp]

theorem saturatedChartStrongInclusion_parent_admissible (i : (S).presentation.atlas.Index) :
    (saturatedChartStrongInclusion A i).baseMap ''
        range ((saturatedChartProbe A i).atlas.presentation.atlas.chart
          (saturatedChartProbe A i).chart) ⊆
      range (A.presentation.atlas.chart (A.presentation.atlas.saturatedRepresentative i).index) := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨(A.presentation.atlas.saturatedRepresentative i).domain.spectrumMap x, rfl⟩

private theorem saturated_parent_restriction_heq (i : (S).presentation.atlas.Index)
    (h : range ((S).presentation.atlas.chart i) ⊆ range ((S).presentation.atlas.chart
      (A.presentation.atlas.originalSaturatedIndex (A.presentation.atlas.saturatedRepresentative i).index))) :
    HEq ((S).presentation.atlas.restriction i _ h)
      (A.presentation.atlas.saturatedRepresentative i).domain.baseMap := by
  let a := A.presentation.atlas
  let U := a.saturatedRepresentative i
  have key (V : LocalDomain a) (hV : V = a.originalLocalDomain U.index) (f : U ⟶ V) :
      HEq f.restriction U.domain.baseMap := by
    subst V
    have hm := a.domainRestriction_comp_baseMap U.index U.index U.domain
      (Domain.whole K (a.algebra U.index)) f.subset
    rw [a.domainChartRestriction_self] at hm
    rw [f.restriction_eq]
    exact heq_of_eq ((BoundedAlgHom.comp_id _).symm.trans hm)
  exact key _ (a.saturatedRepresentative_original U.index) (a.saturatedInclusion i _ h)

set_option maxHeartbeats 800000 in
/-- On the greatest chart the normalized inclusion pulls back the parent
algebra by the structural map of the stored full domain. -/
theorem saturatedChartStrongInclusion_pullback_parent (i : (S).presentation.atlas.Index) :
    (saturatedChartStrongInclusion A i).pullback (saturatedChartProbe A i).chart
        (A.presentation.atlas.saturatedRepresentative i).index
        (saturatedChartStrongInclusion_parent_admissible A i) =
      (A.presentation.atlas.saturatedRepresentative i).domain.baseMap := by
  let D := saturatedChartDomain A i
  let a := A.presentation.atlas
  let d := D.presentation.atlas
  let t := (saturatedChartProbe A i).chart
  let T := d.originalSaturatedIndex t
  let j := (a.saturatedRepresentative i).index
  let J := a.originalSaturatedIndex j
  let f := D.saturationIso.hom
  let g := (S).domainInclusion ((S).chartDomain i)
  have ht : f.baseMap '' range (D.presentation.saturatedPresentation.atlas.chart T) ⊆
      range (d.chart t) := by
    change id '' range (d.saturatedAtlas.chart T) ⊆ range (d.chart t)
    rw [image_id, d.saturatedAtlas_original_range]
  have h : range ((S).presentation.atlas.chart i) ⊆ range ((S).presentation.atlas.chart J) :=
    StrongHom.saturated_chart_subset_parent (A := A.presentation) i
  have hj : g.baseMap '' range (d.chart t) ⊆ range ((S).presentation.atlas.chart J) := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact h (mem_range_self x)
  let hparent := saturatedChartStrongInclusion_parent_admissible A i
  have hp := (saturatedChartMap A i).originalPullback_heq t j hparent
  change HEq ((saturatedChartStrongInclusion A i).pullback t j hparent) _ at hp
  have hcomp := f.saturatedComp_pullback g
    (SaturatedAtlasPresentation.ofSaturation D.presentation).hasAllLocalDomains
    D.hasAllLocalDomains T t J ht hj ((saturatedChartMap A i).original_admissible t j hparent)
  have hf := D.presentation.directFromSaturation_pullback_original_heq t ht
  have hg : HEq (g.pullback t J hj) (a.saturatedRepresentative i).domain.baseMap :=
    saturated_parent_restriction_heq A i h
  have he := BoundedAlgHom.comp_heq (d.saturatedAtlas_original_algebra t) rfl
    (a.saturatedAtlas_original_algebra j) hf hg
  exact eq_of_heq (hp.trans ((heq_of_eq hcomp).trans
    (he.trans (heq_of_eq (BoundedAlgHom.id_comp _)))))

/-- The point image of the normalized probe is the image of the stored
domain spectrum inside the original ambient parent chart. -/
theorem range_underlyingMap_saturatedChartProbe (i : (S).presentation.atlas.Index) :
    range (underlyingMap (saturatedChartProbe A i).arrow) =
      range (fun x : BanachSpectrum (saturatedChartProbe A i).algebra =>
        A.presentation.atlas.chart (A.presentation.atlas.saturatedRepresentative i).index
          (BanachSpectrum.comap
            (A.presentation.atlas.saturatedRepresentative i).domain.baseMap.toBoundedRingHom x)) := by
  let V := saturatedChartProbe A i
  let f := saturatedChartStrongInclusion A i
  let j := (A.presentation.atlas.saturatedRepresentative i).index
  have hf : underlyingMap V.arrow = TopCat.ofHom f.baseMap := by
    change underlyingSpaceFunctor.map ((fixedFieldAnalyticInclusion K).map V.inclusion) = _
    rw [underlyingSpaceFunctor_map_fixedFieldAnalyticInclusion,
      ← localizationFunctor_map_saturatedChartStrongInclusion A i]
    exact CompatibleAtlasPresentation.localizedSpaceFunctor_map f
  have hc (x : BanachSpectrum V.algebra) :
      A.presentation.atlas.chart j (BanachSpectrum.comap
        (A.presentation.atlas.saturatedRepresentative i).domain.baseMap.toBoundedRingHom x) =
        f.baseMap (V.atlas.presentation.atlas.chart V.chart x) := by
    rw [← saturatedChartStrongInclusion_pullback_parent A i]
    exact f.chart_comm _ _ _ x
  rw [hf]
  apply Subset.antisymm
  · rintro _ ⟨y, rfl⟩
    obtain ⟨t, ht⟩ := V.atlas.presentation.atlas.exists_mem_range_chart y
    obtain ⟨x, hx⟩ := V.contains t ht
    exact ⟨x, (hc x).trans (congrArg f.baseMap hx)⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (hc x).symm⟩

/-- Every `SemilinearAffinoidProbe` is isomorphic over the ambient space to the
probe of a saturated chart. Its `isAffinoidDomain` field supplies the chart, which
is a full affinoid domain of one chart of the original atlas. The isomorphism
preserves the full analytic maps over the ambient space. -/
theorem exists_iso_saturatedChartProbe (U : SemilinearAffinoidProbe (withField K ((Q).obj A))) :
    ∃ (i : (S).presentation.atlas.Index)
      (b : (Q).obj U.atlas ≅ (Q).obj (saturatedChartProbe A i).atlas),
      (fixedFieldAnalyticInclusion K).map b.hom ≫ (saturatedChartProbe A i).arrow = U.arrow := by
  obtain ⟨i, c, hc⟩ := U.isAffinoidDomain
  change (S).presentation.atlas.Index at i
  change (R).obj ((Q).obj U.atlas) ≅
    SaturatedAtlasPresentation.localizationFunctor.obj (saturatedChartDomain A i) at c
  let d := c ≪≫ (saturatedChartComparison A i).symm
  let b : (Q).obj U.atlas ≅ (Q).obj (saturatedChartProbe A i).atlas := (R).preimageIso d
  have hb : (R).map b.hom = d.hom :=
    Functor.map_preimage _ _
  refine ⟨i, b, ?_⟩
  change (fixedFieldAnalyticInclusion K).map b.hom ≫
    (fixedFieldAnalyticInclusion K).map (saturatedChartProbe A i).inclusion =
    (fixedFieldAnalyticInclusion K).map U.inclusion
  rw [← Functor.map_comp]
  apply congrArg (fixedFieldAnalyticInclusion K).map
  apply (R).map_injective
  change (R).map U.inclusion =
    c.hom ≫ (S).localizedDomainInclusion ((S).chartDomain i) at hc
  rw [Functor.map_comp, hb, localizedSaturationFunctor_map_saturatedChartProbe_inclusion, hc]
  dsimp [d]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end Langlands.Analytic.SpaceOverField.SemilinearAffinoidProbe
