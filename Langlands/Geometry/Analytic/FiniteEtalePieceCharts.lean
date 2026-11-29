import Langlands.Geometry.Analytic.FiniteEtaleCoverRefinements
import Langlands.Geometry.Analytic.PairSystemLocalizedMorphisms
import Langlands.Geometry.Analytic.LocalizedChartCoverGluing

/-! # Small chart spectra of full recognitions and finite étale pieces -/

noncomputable section

universe u v

open CategoryTheory Set

namespace Langlands.Analytic

open PresentedAffinoidAlgebra IndexedAffinoidAtlas
open scoped Topology

namespace SaturatedAtlasPresentation

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- A strong map carries the small spectrum of a source chart into the small spectrum of
an admissible target chart through the bounded pullback. -/
theorem smallChartSpectrumInclusion_comp {A B : SaturatedAtlasPresentation.{u, v, v} K}
    (f : A ⟶ B) (i : A.presentation.atlas.Index) (j : B.presentation.atlas.Index)
    (h : f.baseMap '' range (A.presentation.atlas.chart i) ⊆
      range (B.presentation.atlas.chart j)) :
    letI : Small.{v} (BanachSpectrum (A.presentation.atlas.algebra i)) :=
      small_of_injective (A.presentation.atlas.isEmbedding_chart i).injective
    letI : Small.{v} (BanachSpectrum (B.presentation.atlas.algebra j)) :=
      small_of_injective (B.presentation.atlas.isEmbedding_chart j).injective
    A.smallChartSpectrumInclusion i ≫ f =
      SmallAffinoidSpectrum.map (f.pullback i j h) ≫ B.smallChartSpectrumInclusion j := by
  let : Small.{v} (BanachSpectrum (A.presentation.atlas.algebra i)) :=
    small_of_injective (A.presentation.atlas.isEmbedding_chart i).injective
  let : Small.{v} (BanachSpectrum (B.presentation.atlas.algebra j)) :=
    small_of_injective (B.presentation.atlas.isEmbedding_chart j).injective
  let R := A.presentation.atlas.algebra i
  let Q := B.presentation.atlas.algebra j
  have h₁ := SmallAffinoidSpectrum.chartMap_comp R i (BoundedAlgHom.id K R) f j h
  have h₂ := SmallAffinoidSpectrum.map_comp_chartMap (f.pullback i j h) j
    (BoundedAlgHom.id K Q)
  rw [BoundedAlgHom.id_comp] at h₁
  rw [BoundedAlgHom.comp_id] at h₂
  exact h₁.trans h₂.symm

variable {P Q : AffinoidAtlasPresentation.{u, v, v} K}
  (g : AffinoidAtlasPresentation.StrongHom P.saturatedPresentation Q.saturatedPresentation)

set_option backward.isDefEq.respectTransparency false in
/-- The localized full-recognition map of a strong map carries the small spectrum of a
recognized source chart into that of an admissible recognized target chart. -/
theorem smallChartSpectrumInclusion_comp_fullRecognition
    (V : P.atlas.saturatedAtlas.RecognizedSubset) (W : Q.atlas.saturatedAtlas.RecognizedSubset)
    (h : g.baseMap '' range V.chart ⊆ range W.chart) :
    letI : Small.{v} (BanachSpectrum (P.fullRecognitionPresentation.atlas.algebra V)) :=
      small_of_injective (P.fullRecognitionPresentation.atlas.isEmbedding_chart V).injective
    letI : Small.{v} (BanachSpectrum (Q.fullRecognitionPresentation.atlas.algebra W)) :=
      small_of_injective (Q.fullRecognitionPresentation.atlas.isEmbedding_chart W).injective
    localizationFunctor.map ((ofFullRecognition P).smallChartSpectrumInclusion V) ≫
        g.fullRecognitionLocalizedHom =
      localizationFunctor.map
          (SmallAffinoidSpectrum.map.{u, v} (g.fullRecognitionPairs.pullback V W h)) ≫
        localizationFunctor.map ((ofFullRecognition Q).smallChartSpectrumInclusion W) := by
  let : Small.{v} (BanachSpectrum (P.fullRecognitionPresentation.atlas.algebra V)) :=
    small_of_injective (P.fullRecognitionPresentation.atlas.isEmbedding_chart V).injective
  let : Small.{v} (BanachSpectrum (Q.fullRecognitionPresentation.atlas.algebra W)) :=
    small_of_injective (Q.fullRecognitionPresentation.atlas.isEmbedding_chart W).injective
  let p := g.fullRecognitionPairs
  let hp := g.fullRecognitionPairs_localCondition
  let N := admissibleNet (A := ofFullRecognition P) (B := ofFullRecognition Q) p hp
  let k : N.presentation.atlas.Index := ⟨V, W, h⟩
  let a := admissibleNetInclusion (A := ofFullRecognition P) (B := ofFullRecognition Q) p hp
  let b := admissibleNetMap (A := ofFullRecognition P) (B := ofFullRecognition Q) p hp
  have hk : a.baseMap '' range (N.presentation.atlas.chart k) ⊆
      range ((ofFullRecognition P).presentation.atlas.chart V) := by
    change (id : P.space → P.space) '' range V.chart ⊆ range V.chart
    rw [image_id]
  let : Small.{v} (BanachSpectrum ((ofFullRecognition P).presentation.atlas.algebra V)) :=
    small_of_injective ((ofFullRecognition P).presentation.atlas.isEmbedding_chart V).injective
  let : Small.{v} (BanachSpectrum (N.presentation.atlas.algebra k)) :=
    small_of_injective (N.presentation.atlas.isEmbedding_chart k).injective
  have ha := smallChartSpectrumInclusion_comp a k V hk
  have hId : a.pullback k V hk = BoundedAlgHom.id K V.algebra := V.restriction_self
  have hChart : localizationFunctor.map (N.smallChartSpectrumInclusion k) ≫
      localizationFunctor.map a =
      localizationFunctor.map ((ofFullRecognition P).smallChartSpectrumInclusion V) := by
    have hm : SmallAffinoidSpectrum.map.{u, v} (a.pullback k V hk) = 𝟙 _ := by
      rw [hId]
      exact SmallAffinoidSpectrum.map_id _
    rw [← Functor.map_comp, ha, hm, Category.id_comp]
  have hNet : localizationFunctor.map a ≫ g.fullRecognitionLocalizedHom =
      localizationFunctor.map b :=
    localizationFunctor_map_admissibleNetInclusion_comp
      (A := ofFullRecognition P) (B := ofFullRecognition Q) p hp
  have hb := smallChartSpectrumInclusion_comp b k W h
  calc
    _ = (localizationFunctor.map (N.smallChartSpectrumInclusion k) ≫
          localizationFunctor.map a) ≫ g.fullRecognitionLocalizedHom :=
      congrArg (· ≫ g.fullRecognitionLocalizedHom) hChart.symm
    _ = localizationFunctor.map (N.smallChartSpectrumInclusion k) ≫
          localizationFunctor.map b := (Category.assoc _ _ _).trans
      (congrArg (localizationFunctor.map (N.smallChartSpectrumInclusion k) ≫ ·) hNet)
    _ = _ := by
      rw [← Functor.map_comp, hb, Functor.map_comp]
      rfl

end SaturatedAtlasPresentation

namespace AffinoidAtlasPresentation.StrongHom

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : AffinoidAtlasPresentation.{u, v, v} K}
  {g : StrongHom A.saturatedPresentation B.saturatedPresentation}

/-- `IsEtaleAllPieces.exists_surjective_finiteEtalePair`, also recording that the source
piece is the inverse image of the target subchart in an open neighbourhood of the point. -/
theorem IsEtaleAllPieces.exists_surjective_finiteEtalePair_open
    (he : g.IsEtaleAllPieces) (y : A.space) (j : B.atlas.saturatedAtlas.Index)
    (x : BanachSpectrum (B.atlas.saturatedAtlas.algebra j))
    (hx : B.atlas.saturatedAtlas.chart j x = g.baseMap y) :
    ∃ (k : B.atlas.saturatedAtlas.Index) (P : A.atlas.saturatedAtlas.RecognizedSubset)
      (h : g.baseMap '' range P.chart ⊆
        range (B.atlas.saturatedAtlas.originalRecognitionIndex k).chart)
      (V : Set A.space),
      let W := B.atlas.saturatedAtlas.originalRecognitionIndex k
      IsOpen V ∧ y ∈ V ∧ P.locus = V ∩ g.baseMap ⁻¹' W.locus ∧
      W.locus ⊆ range (B.atlas.saturatedAtlas.chart j) ∧
      B.atlas.saturatedAtlas.chart j ⁻¹' W.locus ∈ 𝓝 x ∧
      (g.fullRecognitionPairs.pullback P W h).IsFiniteBanach ∧
      (g.fullRecognitionPairs.pullback P W h).AlgebraicallyFiniteEtale ∧
      Function.Surjective
        (BanachSpectrum.comap (g.fullRecognitionPairs.pullback P W h).toBoundedRingHom) := by
  obtain ⟨O, -, hyO, hO⟩ := he y
  obtain ⟨V, U, hV, -, hyV, -, hf, -⟩ := (hO y hyO).2.exists_small (Filter.univ_mem)
  have hf' := he.isFiniteEtaleOver hV hf
  have hVim : g.baseMap '' V ∈ 𝓝 (g.baseMap y) :=
    (he.isOpenMap V hV).mem_nhds ⟨y, hyV, rfl⟩
  let a := B.atlas.saturatedAtlas
  have hpre : a.chart j ⁻¹' (g.baseMap '' V) ∈ 𝓝 x :=
    (a.isEmbedding_chart j).continuous.continuousAt.preimage_mem_nhds (hx.symm ▸ hVim)
  obtain ⟨d, hd, hsub⟩ := RationalChart.exists_rational_neighborhood x _ hpre
  let ha := B.atlas.saturatedAtlas_hasAllLocalDomains
  let k := ha.domainChartIndex j d.toDomain
  let W := a.originalRecognitionIndex k
  have hW : W.locus = a.chart j '' d.locus :=
    (show W.locus = range (a.chart k) from rfl).trans (ha.range_domainChartIndex j d.toDomain)
  have hWim : W.locus ⊆ g.baseMap '' V := by
    rw [hW]
    rintro _ ⟨s, hs, rfl⟩
    exact hsub hs
  have hWn : a.chart j ⁻¹' W.locus ∈ 𝓝 x := by
    rw [hW, preimage_image_eq _ (a.isEmbedding_chart j).injective]
    exact hd
  obtain ⟨P, h, hP, hfin, het⟩ := hf'.2 W (hWim.trans hf'.1)
  refine ⟨k, P, h, V, hV, hyV, hP, ?_, hWn, hfin, het, ?_⟩
  · rw [hW]
    exact image_subset_range _ _
  · intro t
    have ht : W.chart t ∈ W.locus := W.range_chart ▸ mem_range_self t
    obtain ⟨z, hzV, hz⟩ := hWim ht
    have hzP : z ∈ range P.chart := by
      rw [P.range_chart, hP]
      exact ⟨hzV, show g.baseMap z ∈ W.locus from hz.symm ▸ ht⟩
    obtain ⟨s, hs⟩ := hzP
    refine ⟨s, W.isEmbedding_chart.injective ?_⟩
    exact (g.fullRecognitionPairs.chart_comm P W h s).trans ((congrArg g.baseMap hs).trans hz)

end AffinoidAtlasPresentation.StrongHom

end Langlands.Analytic
