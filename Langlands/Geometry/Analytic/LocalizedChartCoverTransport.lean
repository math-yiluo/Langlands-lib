import Langlands.Geometry.Analytic.LocalizedChartTransport

/-! # Finite common charts along localized analytic isomorphisms -/

noncomputable section

open CategoryTheory Set

universe u v w

namespace Langlands.Analytic.SaturatedAtlasPresentation

open PresentedAffinoidAlgebra

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : SaturatedAtlasPresentation.{u, v, w} K}

/-- A finite cover of a source chart by contained charts whose restrictions
of a localized isomorphism are actual target chart isomorphisms. -/
structure LocalizedChartCover (e : localizationFunctor.obj A ≅ localizationFunctor.obj B)
    (i : A.presentation.atlas.Index) where
  size : ℕ
  source : Fin size → A.presentation.atlas.Index
  target : Fin size → B.presentation.atlas.Index
  source_subset : ∀ j, range (A.presentation.atlas.chart (source j)) ⊆
    range (A.presentation.atlas.chart i)
  covers : range (A.presentation.atlas.chart i) ⊆
    ⋃ j, range (A.presentation.atlas.chart (source j))
  comparison : ∀ j, localizationFunctor.obj (A.domain (A.chartDomain (source j))) ≅
    localizationFunctor.obj (B.domain (B.chartDomain (target j)))
  comparison_comm : ∀ j,
    (comparison j).hom ≫ B.localizedDomainInclusion (B.chartDomain (target j)) =
      A.localizedDomainInclusion (A.chartDomain (source j)) ≫ e.hom

set_option maxHeartbeats 500000 in
/-- A common full quasi-isomorphism roof yields the finite chart cover.
Take a finite chart cover of the compact preimage and transport each
chart by both legs of the roof. -/
def localizedChartCover (e : localizationFunctor.obj A ≅ localizationFunctor.obj B)
    (i : A.presentation.atlas.Index) : LocalizedChartCover e i := by
  apply Classical.choice
  let τ := quasiIsoFractionOfIso e
  let φ := τ.val
  have hs : φ.s.IsQuasiIso := φ.hs
  have hf : φ.f.IsQuasiIso := τ.property
  let E := QuasiIsoDomainRestriction.preimageDomain φ.s (A.chartDomain i)
  have hcompact : IsCompact E.carrier :=
    hs.1.homeomorph.isCompact_preimage.2 (A.isCompactDomain_chartDomain i).1
  obtain ⟨S, hSf, hcharts, hcover⟩ := φ.X'.exists_finite_charts_of_isCompact E hcompact
  let := hSf.fintype
  let d := (Fintype.equivFin S).symm
  have hpiece (j : Fin (Fintype.card S)) := hcharts (d j).val (d j).property
  choose c hc hcE using hpiece
  have hsource (j : Fin (Fintype.card S)) :=
    exists_chart_iso_of_isDomainEmbedding φ.s ⟨hs.1.isEmbedding, hs.2⟩ (c j)
  have htarget (j : Fin (Fintype.card S)) :=
    exists_chart_iso_of_isDomainEmbedding φ.f ⟨hf.1.isEmbedding, hf.2⟩ (c j)
  choose source hsourceLoc sourceIso hsourceComm using hsource
  choose target _ targetIso htargetComm using htarget
  have hφ : localizationFunctor.map φ.s ≫ e.hom = localizationFunctor.map φ.f :=
    (congrArg (fun γ => localizationFunctor.map φ.s ≫ γ)
      (localizedRightFraction_quasiIsoFractionOfIso e).symm).trans
        (localizationFunctor_map_s_comp_localizedRightFraction φ)
  refine ⟨⟨Fintype.card S, source, target, ?_, ?_, fun j => (sourceIso j).symm ≪≫ targetIso j, ?_⟩⟩
  · intro j
    rw [hsourceLoc j, hc j]
    rintro _ ⟨x, hx, rfl⟩
    exact hcE j hx
  · intro x hx
    obtain ⟨y, rfl⟩ := hs.1.surjective x
    obtain ⟨V, hV, hy⟩ := mem_sUnion.mp (hcover hx)
    let j := d.symm ⟨V, hV⟩
    refine mem_iUnion.mpr ⟨j, ?_⟩
    rw [hsourceLoc j, hc j]
    exact mem_image_of_mem _ (by simpa only [j, Equiv.apply_symm_apply] using hy)
  · intro j
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [htargetComm j, ← hφ, ← Category.assoc
      (φ.X'.localizedDomainInclusion (φ.X'.chartDomain (c j))) (localizationFunctor.map φ.s),
      ← hsourceComm j]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

namespace LocalizedChartCover

variable {e : localizationFunctor.obj A ≅ localizationFunctor.obj B}
  {i : A.presentation.atlas.Index} (c : LocalizedChartCover e i)

/-- The transported source charts, with the original bounded restrictions,
form a represented affinoid cover of the whole parent spectrum. -/
def finiteCover : Domain.FiniteCover (Domain.whole K (A.presentation.atlas.algebra i)) where
  size := c.size
  obj j := A.presentation.atlas.restrictionDomain (c.source j) i (c.source_subset j)
  map j := Domain.inclusionOfSubset _ _ (subset_univ _)
  covers x _ := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (c.covers (mem_range_self x))
    exact ⟨j, hj⟩

theorem finiteCover_restriction (j : Fin c.size) :
    (c.finiteCover.map j).restriction =
      A.presentation.atlas.restriction (c.source j) i (c.source_subset j) :=
  Domain.restriction_toWhole _

end LocalizedChartCover

end Langlands.Analytic.SaturatedAtlasPresentation
