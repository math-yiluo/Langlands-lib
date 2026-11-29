import Langlands.Geometry.Analytic.LocalizedSigmaComponents
import Langlands.Geometry.Analytic.StrongIsoQuasiIso
import Langlands.Geometry.Analytic.TopChartSpectralTests

/-! # Composition and recognition of strong domain embeddings -/

noncomputable section

open CategoryTheory Set Topology

set_option autoImplicit false

universe u v w

namespace Langlands.Analytic

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

namespace AffinoidAtlasPresentation.StrongHom.IsDomainEmbedding

variable {A B C : AffinoidAtlasPresentation.{u, v, w} K}

/-- Restriction from the constructed saturations preserves the domain embedding
condition, including representation on all original chart pairs. -/
theorem originalRestriction
    {F : StrongHom A.saturatedPresentation B.saturatedPresentation}
    (hF : F.IsDomainEmbedding) : F.originalRestriction.toStrongHom.IsDomainEmbedding := by
  refine ⟨hF.1, ?_⟩
  intro i j h
  rw [← F.originalRestriction.toStrongHom.range_pullback i j h]
  apply (PresentedAffinoidAlgebra.represents_range_iff_of_heq
    (A.atlas.saturatedAtlas_original_algebra i)
    (B.atlas.saturatedAtlas_original_algebra j) (F.originalPullback_heq i j h).symm).mp
  let I := A.atlas.originalSaturatedIndex i
  let J := B.atlas.originalSaturatedIndex j
  let hIJ := F.original_admissible i j h
  exact (congrArg (PresentedAffinoidAlgebra.Represents K (F.pullback I J hIJ))
    (F.range_pullback I J hIJ)).mpr (hF.2 I J hIJ)

/-- Composition keeps the full representations at every admissible pair.
Use a chain of domain maps on intermediate charts and change the target chart. -/
theorem saturatedComp {f : StrongHom A B} {g : StrongHom B C}
    (hf : f.IsDomainEmbedding) (hg : g.IsDomainEmbedding)
    (ha : A.atlas.HasAllLocalDomains) (hb : B.atlas.HasAllLocalDomains) :
    (f.saturatedComp g ha hb).IsDomainEmbedding := by
  refine ⟨hg.1.comp hf.1, ?_⟩
  intro i k h
  obtain ⟨j, hfij⟩ := f.target_exists i
  obtain ⟨p, hgjp⟩ := g.target_exists j
  have hchain := (hg.2 j p hgjp).comp_of_injective (hf.2 i j hfij)
    (hg.isEmbedding_pullback j p hgjp).injective
  have hchange := C.atlas.represents_changeMapChart p k (A.atlas.algebra i)
    (f.chainPullback g i j p hfij hgjp) hchain
    (f.chainPullback_image_chart g i j p k hfij hgjp h)
  rw [f.mapChartImage_chainPullback g i j p hfij hgjp] at hchange
  change PresentedAffinoidAlgebra.Represents K (f.saturatedCompPullback g i k h)
    (C.atlas.chart k ⁻¹' ((g.baseMap.comp f.baseMap) '' range (A.atlas.chart i)))
  rw [f.saturatedCompPullback_eq_chainChange g ha hb i j p k hfij hgjp h]
  exact hchange

end AffinoidAtlasPresentation.StrongHom.IsDomainEmbedding

namespace AffinoidAtlasPresentation.CompatibleStrongHom

variable {A B C : AffinoidAtlasPresentation.{u, v, w} K}

theorem isDomainEmbedding_saturationExtension_iff (f : CompatibleStrongHom A B) :
    f.saturationExtension.IsDomainEmbedding ↔ f.toStrongHom.IsDomainEmbedding := by
  constructor
  · intro h
    have hr := h.originalRestriction
    rw [f.originalRestriction_saturationExtension] at hr
    exact hr
  · exact fun h => h.saturationExtension f.coherent

/-- Domain embeddings compose on the original compatible atlases. -/
theorem isDomainEmbedding_comp {f : CompatibleStrongHom A B} {g : CompatibleStrongHom B C}
    (hf : f.toStrongHom.IsDomainEmbedding) (hg : g.toStrongHom.IsDomainEmbedding) :
    (f.comp g).toStrongHom.IsDomainEmbedding := by
  apply ((f.comp g).isDomainEmbedding_saturationExtension_iff).mp
  rw [saturationExtension_comp]
  exact (hf.saturationExtension f.coherent).saturatedComp
    (hg.saturationExtension g.coherent) A.atlas.saturatedAtlas_hasAllLocalDomains
    B.atlas.saturatedAtlas_hasAllLocalDomains

end AffinoidAtlasPresentation.CompatibleStrongHom

namespace CompatibleAtlasPresentation

/-- A compatible strong isomorphism is a full quasi-isomorphism. -/
theorem isQuasiIso_of_isIso {A B : CompatibleAtlasPresentation.{u, v, w} K}
    (f : A ⟶ B) [IsIso f] : f.toStrongHom.IsQuasiIso :=
  (quasiIsomorphisms_saturationFunctor_map_iff f).mp
    (SaturatedAtlasPresentation.isQuasiIso_of_isIso (saturationFunctor.map f))

end CompatibleAtlasPresentation

namespace SaturatedAtlasPresentation

variable {A B : SaturatedAtlasPresentation.{u, v, w} K}

/-- Construct the target chart and the localized isomorphism identifying
a greatest-chart strong domain embedding with that chart domain. -/
def greatestChartDomainComparison
    (f : A ⟶ B) (hf : f.IsDomainEmbedding) (i : A.presentation.atlas.Index)
    (hi : ∀ j, range (A.presentation.atlas.chart j) ⊆ range (A.presentation.atlas.chart i)) :
    Σ c : B.presentation.atlas.Index,
      {e : localizationFunctor.obj A ≅ localizationFunctor.obj (B.domain (B.chartDomain c)) //
        localizationFunctor.map f = e.hom ≫ B.localizedDomainInclusion (B.chartDomain c)} := by
  apply Classical.choice
  obtain ⟨j, hj⟩ := f.target_exists i
  obtain ⟨c, hc⟩ := B.hasAllLocalDomains.exists_chart
    (⟨j, hf.localDomain i j hj⟩ : IndexedAffinoidAtlas.LocalDomain B.presentation.atlas)
  have hr : range (B.presentation.atlas.chart c) = range f.baseMap := by
    rw [hc]
    change B.presentation.atlas.chart j '' (B.presentation.atlas.chart j ⁻¹'
      (f.baseMap '' range (A.presentation.atlas.chart i))) = range f.baseMap
    rw [image_preimage_eq_of_subset hj, range_greatestChart_eq_univ i hi, image_univ]
  let D := B.chartDomain c
  have himage (x : A.presentation.space) : f.baseMap x ∈ D := by
    change f.baseMap x ∈ range (B.presentation.atlas.chart c)
    rw [hr]
    exact mem_range_self x
  let P := domainSourceSelection f D himage
  have hsurj : ∀ y ∈ D.carrier, ∃ x, f.baseMap x = y := by
    intro y hy
    change y ∈ range (B.presentation.atlas.chart c) at hy
    rw [hr] at hy
    exact hy
  have hq := isQuasiIso_domainFactor f hf D himage hsurj
  let hP := isQuasiIso_refiningSubatlasInclusion P
  let e := localizedQuasiIso _ hP
  let d := localizedQuasiIso _ hq
  exact ⟨⟨c, e.symm ≪≫ d, by
    change localizationFunctor.map f = (e.inv ≫ d.hom) ≫
      localizationFunctor.map (B.originalDomainInclusion D)
    rw [Category.assoc, show d.hom = _ from localizedQuasiIso_hom _ hq,
      ← Functor.map_comp, domainFactor_comp_inclusion f D himage, Functor.map_comp,
      ← localizedQuasiIso_hom _ hP, Iso.inv_hom_id_assoc]⟩⟩

/-- A strong domain embedding from a greatest-chart source represents the
affinoid domain of a chart of the saturated target. -/
theorem isAffinoidDomainEmbedding_map_of_greatestChart
    (f : A ⟶ B) (hf : f.IsDomainEmbedding) (i : A.presentation.atlas.Index)
    (hi : ∀ j, range (A.presentation.atlas.chart j) ⊆ range (A.presentation.atlas.chart i)) :
    IsAffinoidDomainEmbedding (localizationFunctor.map f) := by
  let c := greatestChartDomainComparison f hf i hi
  exact ⟨c.1, c.2.val, c.2.property⟩

end SaturatedAtlasPresentation

end Langlands.Analytic
