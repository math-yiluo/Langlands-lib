import Langlands.Geometry.Analytic.DisjointUnionDomainEmbeddings
import Langlands.Geometry.Analytic.LocalizedChartTransport
import Langlands.Geometry.Analytic.LocalizedSigmaNearness

/-! # Chart domains of a disjoint union come from its components -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Set

set_option backward.isDefEq.respectTransparency false

universe u v z

namespace Langlands.Analytic.SaturatedAtlasPresentation

open IndexedAffinoidAtlas

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {J : Type z} (T : J → SaturatedAtlasPresentation.{u, max z v, max z v} K)

local notation "S" => sigmaPresentation T
local notation "C" => localizedSigmaCofan (fun j => localizationFunctor.obj (T j))

/-- A chart domain in the chosen sum, with its realization as a chart of
one of the original components and its equality over the sum. -/
structure SigmaChartComponent (i : (S).presentation.atlas.Index) where
  label : J
  chart : (T label).presentation.atlas.Index
  comparison : localizationFunctor.obj ((S).domain ((S).chartDomain i)) ≅
    localizationFunctor.obj ((T label).domain ((T label).chartDomain chart))
  comparison_comm : comparison.hom ≫
      (T label).localizedDomainInclusion ((T label).chartDomain chart) ≫ (C).inj label =
    (S).localizedDomainInclusion ((S).chartDomain i)

set_option maxHeartbeats 500000 in
/-- Locate the chart in the component of its original parent. The
comparison includes the full localized chart-domain square. -/
def sigmaChartComponent (i : (S).presentation.atlas.Index) : SigmaChartComponent T i := by
  apply Classical.choice
  obtain ⟨D, hD⟩ := i.property
  let j := D.index.1
  let N := nonemptyReplacement (T j)
  let D' : LocalDomain (nonemptyFamily T j).atlas := ⟨D.index.2, D.domain⟩
  let k : N.presentation.atlas.Index := ⟨D'.locus, D', rfl⟩
  obtain ⟨i', hi', e, he⟩ := exists_chart_iso_of_isDomainEmbedding ((sigmaCofan T).inj j)
    (isDomainEmbedding_sigmaCofan_inj T j) k
  have hki : ((sigmaCofan T).inj j).baseMap '' range (N.presentation.atlas.chart k) = i.val := by
    rw [show range (N.presentation.atlas.chart k) = D'.locus from range_saturatedChart _ k, ← hD]
    let inj := Sigma.mk (β := fun l => (nonemptyFamily T l).space) j
    change inj '' ((nonemptyFamily T j).atlas.chart D'.index '' D'.domain.locus) =
      (fun x => inj ((nonemptyFamily T j).atlas.chart D'.index x)) '' D'.domain.locus
    exact Set.image_image _ _ _
  have hii : i' = i := Subtype.ext ((range_saturatedChart _ i').symm.trans (hi'.trans hki))
  subst i'
  let m := nonemptyReplacementHom (T j)
  have hm := isQuasiIso_nonemptyReplacementHom (T j)
  obtain ⟨i'', _, e', he'⟩ := exists_chart_iso_of_isDomainEmbedding m ⟨hm.1.isEmbedding, hm.2⟩ k
  refine ⟨⟨j, i'', e.symm ≪≫ e', ?_⟩⟩
  have hsum : localizationFunctor.map m ≫ (C).inj j =
      localizationFunctor.map ((sigmaCofan T).inj j) :=
    localizationFunctor_map_nonemptyReplacementHom_comp_localizedSigmaCofan_inj
      (fun j => localizationFunctor.obj (T j)) j
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc e'.hom, he', Category.assoc,
    hsum, ← he, Iso.inv_hom_id_assoc]
  rfl

end Langlands.Analytic.SaturatedAtlasPresentation
