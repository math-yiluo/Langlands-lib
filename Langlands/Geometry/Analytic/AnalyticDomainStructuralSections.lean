import Langlands.Geometry.Analytic.OriginalDomainSectionSheaf
import Langlands.Geometry.Analytic.LocalizedChartSections
import Langlands.Geometry.Analytic.QuotientChartRepresentatives
import Langlands.Geometry.Analytic.AnalyticDomainSpaces

/-! # The structural section sheaf and actual analytic domain inclusions -/

noncomputable section

open CategoryTheory Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace Langlands.Analytic.SaturatedAtlasPresentation

open IndexedAffinoidAtlas.OriginalChartDomain

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (A : SaturatedAtlasPresentation.{u, v, w} K)

/-- The actual strong map of nested analytic domains pulls chart sections
back by retaining the components inside the smaller domain. -/
theorem chartSectionPullback_domainMap {D E : A.AnalyticDomain} (h : D ≤ E) :
    CompatibleAtlasPresentation.chartSectionPullback (compatibleFunctor.map (A.domainMap h)) =
      sectionRestriction h := by
  apply AlgHom.ext
  intro s
  apply IndexedAffinoidAtlas.ChartSections.ext
  intro i
  let j : (domainAtlas E).Index := ⟨i.val, i.property.trans h⟩
  let f := compatibleFunctor.map (A.domainMap h)
  have hf : f.baseMap '' range ((domainAtlas D).chart i) ⊆ range ((domainAtlas E).chart j) := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩
  have hp := CompatibleAtlasPresentation.eval_chartSectionPullback f s i j hf
  have hid : f.pullback i j hf = BoundedAlgHom.id K (A.presentation.atlas.algebra i.val) :=
    A.presentation.originalDomainStrongMap_pullback_selected h i hf
  exact hp.trans (congrArg (fun b : BoundedAlgHom K (A.presentation.atlas.algebra i.val)
    (A.presentation.atlas.algebra i.val) => b (IndexedAffinoidAtlas.ChartSections.eval
      (a := domainAtlas E) j s)) hid)

/-- The analytic-domain realization in the actual saturated localization. -/
abbrev localizedDomainFunctor :
    A.AnalyticDomain ⥤ LocalizedCategory.{u, v, w} (K := K) :=
  SourceCategory.domainFunctor A ⋙ SourceCategory.comparisonFunctor

theorem localizedDomainFunctor_map {D E : A.AnalyticDomain} (f : D ⟶ E) :
    A.localizedDomainFunctor.map f = localizationFunctor.map (A.domainMap (leOfHom f)) := by
  change SourceCategory.comparisonFunctor.map (SourceCategory.domainMap (leOfHom f)) = _
  rw [SourceCategory.domainMap_eq_strongFunctor]
  exact Functor.congr_hom SourceCategory.strongFunctor_comparisonFunctor (A.domainMap (leOfHom f))

/-- The structural presheaf is exactly the restriction of the localized
chart section functor along the actual analytic domain realization. -/
def structuralSectionComparison :
    A.localizedDomainFunctor.op ⋙ localizedChartSectionFunctor ≅
      sectionPresheaf A.presentation.atlas :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro D E f
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    change localizedChartSectionFunctor.map (A.localizedDomainFunctor.map f.unop).op =
      CommAlgCat.ofHom (sectionRestriction (leOfHom f.unop))
    rw [A.localizedDomainFunctor_map, localizedChartSectionFunctor_map]
    exact congrArg CommAlgCat.ofHom (A.chartSectionPullback_domainMap (leOfHom f.unop)))

/-- Pullback of the chart section functor to the analytic domain site
is the structural sheaf with the original full chart values. -/
def structuralSectionSheaf :
    Sheaf (quasinetTopology A.presentation.atlas) (CommAlgCat.{max u w} K) :=
  ⟨A.localizedDomainFunctor.op ⋙ localizedChartSectionFunctor,
    (Presheaf.isSheaf_of_iso_iff (J := quasinetTopology A.presentation.atlas)
      A.structuralSectionComparison).mpr sectionPresheaf_isSheaf⟩

end Langlands.Analytic.SaturatedAtlasPresentation
