import Langlands.Geometry.Analytic.AtlasTopology.DisjointUnion
import Langlands.Geometry.Analytic.DomainEtaleFactorizations
import Langlands.Geometry.Analytic.LocalizedSigmaComponents

/-! # Recognition of the analytic image of a strong domain embedding -/

noncomputable section

open CategoryTheory Set

set_option autoImplicit false

universe u v w

namespace Langlands.Analytic.SaturatedAtlasPresentation

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : SaturatedAtlasPresentation.{u, v, w} K} (f : A ⟶ B) (hf : f.IsDomainEmbedding)

/-- The actual image of a strong domain embedding is an analytic domain.
Transport the quasinet of the source along the underlying embedding and
use the represented images of its charts in the saturated target. -/
def strongDomainImage : B.AnalyticDomain where
  carrier := range f.baseMap
  is_domain := by
    have hn := A.presentation.atlas.isOriginalChartDomain_univ
    change AtlasTopology.IsQuasinet
      (AtlasTopology.restrictedFamily (range fun i => range (A.presentation.atlas.chart i)) univ) at hn
    have hi := hn.restrictedFamily_image hf.1
    rw [image_univ] at hi
    refine hi.mono ?_
    rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, hsub, rfl⟩
    obtain ⟨j, hj⟩ := f.target_exists i
    obtain ⟨k, hk⟩ := B.hasAllLocalDomains.exists_chart
      (⟨j, hf.localDomain i j hj⟩ : IndexedAffinoidAtlas.LocalDomain B.presentation.atlas)
    have he : range (B.presentation.atlas.chart k) = f.baseMap '' range (A.presentation.atlas.chart i) := by
      rw [hk]
      exact image_preimage_eq_of_subset hj
    exact ⟨_, ⟨k, he⟩, hsub, rfl⟩

@[simp]
theorem strongDomainImage_carrier :
    (strongDomainImage f hf).carrier = range f.baseMap :=
  rfl

/-- Localization identifies the source of a strong domain embedding with
the analytic domain of its image. The isomorphism comes from the actual
strong corestriction on a refining source atlas. -/
def strongDomainImageIso :
    localizationFunctor.obj A ≅ localizationFunctor.obj (B.domain (strongDomainImage f hf)) := by
  let D := strongDomainImage f hf
  let hm (x : A.presentation.space) : f.baseMap x ∈ D := mem_range_self x
  let P := domainSourceSelection f D hm
  let hP := isQuasiIso_refiningSubatlasInclusion P
  let ht := isQuasiIso_domainFactor f hf D hm (fun _ hy => hy)
  exact (localizedQuasiIso _ hP).symm ≪≫ localizedQuasiIso _ ht

theorem strongDomainImageIso_hom_inclusion :
    (strongDomainImageIso f hf).hom ≫ B.localizedDomainInclusion (strongDomainImage f hf) =
      localizationFunctor.map f := by
  let D := strongDomainImage f hf
  let hm (x : A.presentation.space) : f.baseMap x ∈ D := mem_range_self x
  let P := domainSourceSelection f D hm
  let hP := isQuasiIso_refiningSubatlasInclusion P
  let e := localizedQuasiIso _ hP
  let ht := isQuasiIso_domainFactor f hf D hm (fun _ hy => hy)
  change (e.inv ≫ (localizedQuasiIso _ ht).hom) ≫ localizationFunctor.map (B.originalDomainInclusion D) = _
  rw [localizedQuasiIso_hom, Category.assoc, ← Functor.map_comp,
    domainFactor_comp_inclusion f D hm, Functor.map_comp, ← localizedQuasiIso_hom _ hP,
    Iso.inv_hom_id_assoc]

include hf in
theorem isAnalyticDomainEmbedding_localizationFunctor_map_of_isDomainEmbedding :
    IsAnalyticDomainEmbedding (localizationFunctor.map f) :=
  ⟨strongDomainImage f hf, strongDomainImageIso f hf, (strongDomainImageIso_hom_inclusion f hf).symm⟩

end Langlands.Analytic.SaturatedAtlasPresentation
