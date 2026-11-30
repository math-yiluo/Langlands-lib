import Langlands.Geometry.Analytic.AffinoidTestSectionComparison
import Langlands.Geometry.Analytic.AnalyticDomainStructuralSections
import Langlands.Geometry.Analytic.SemilinearCompactSectionTests

/-! # Domain tests on chart sections and the compact continuity criterion

The absolute value of a chart section at a point, the domain test of an
automorphism on a chart section of an analytic domain, and, for a
topological group, the equivalence of the affinoid continuity condition
with the domain tests on compact analytic domains. -/

noncomputable section

open CategoryTheory Filter Set
open scoped Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v z

namespace Langlands.Analytic.SpaceOverField

open CompatibleAtlasPresentation (localizationFunctor saturationFunctor)
open SemilinearAffinoidProbe

variable {K : CompleteUltrametricField.{u}} (A : K.CompatibleCategory.{u, v})

private abbrev sat : SaturatedAtlasPresentation.{u, max u v, max u v} K := saturationFunctor.obj A
private abbrev ambient : SpaceOverField.{u, v} := withField K (localizationFunctor.obj A)

namespace ChartSections

/-- The absolute value at a point of the space of `A` of a chart section,
defined as the absolute value of its affinoid test section. -/
def absoluteValue (s : ChartSections (ambient A)) (x : A.presentation.space) : ℝ :=
  AffinoidTestSections.absoluteValue A (AffinoidTestSections.ofChartSections s) x

/-- At the image of a spectrum point `x` of a chart `i` of the saturated
atlas, the absolute value is `x` evaluated on the component at `i` of the
corresponding chart section of the saturated atlas. -/
theorem absoluteValue_chart (s : A.presentation.atlas.ChartSections)
    (i : (sat A).presentation.atlas.Index)
    (x : BanachSpectrum ((sat A).presentation.atlas.algebra i)) :
    absoluteValue A s ((sat A).presentation.atlas.chart i x) =
      x (IndexedAffinoidAtlas.ChartSections.eval (a := (sat A).presentation.atlas) i
        ((IndexedAffinoidAtlas.ChartSections.saturationEquiv A.presentation.atlas).symm s)) :=
  (AffinoidTestSections.absoluteValue_chart A (AffinoidTestSections.ofChartSections s) i x).trans
    (congrArg (fun b : (sat A).presentation.atlas.algebra i => x b)
      (AffinoidTestSections.eval_saturatedChartTest_ofChartSections A i s))

/-- The absolute value of a chart section is continuous on the space of `A`. -/
theorem continuous_absoluteValue (s : ChartSections (ambient A)) :
    Continuous (absoluteValue A s) :=
  AffinoidTestSections.continuous_absoluteValue A (AffinoidTestSections.ofChartSections s)

end ChartSections

variable (D : (sat A).AnalyticDomain)

private abbrev domainObject : SpaceOverField.{u, v} :=
  withField K (localizationFunctor.obj (semilinearDomainAtlas A D))

/-- The domain test of `σ` on a chart section `s` of the domain object of
`D` (not assumed compact): some automorphism of the domain object covers
`σ` through the domain arrow, and the absolute value of the pullback
displacement of `s` is at most `ε` at every point of `D`. -/
def IsNearIdentityOnChartSections (σ : Aut (ambient A)) (s : ChartSections (domainObject A D))
    (ε : ℝ) : Prop :=
  ∃ a : Aut (domainObject A D),
    a.asIso.hom ≫ semilinearDomainArrow A D = semilinearDomainArrow A D ≫ σ.asIso.hom ∧
    ∀ x : (semilinearDomainAtlas A D).presentation.space,
      ChartSections.absoluteValue (semilinearDomainAtlas A D)
        (ChartSections.pullback a.asIso.hom s - s) x ≤ ε

private theorem isNearIdentityOnChartSections_iff (σ : Aut (ambient A))
    (s : ChartSections (domainObject A D)) (ε : ℝ) :
    IsNearIdentityOnChartSections A D σ s ε ↔
      IsNearIdentityOnDomain A D σ (AffinoidTestSections.ofChartSections s) ε := by
  simp only [IsNearIdentityOnChartSections, IsNearIdentityOnDomain,
    ChartSections.absoluteValue, map_sub, AffinoidTestSections.pullback_ofChartSections]

variable {G : Type z} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (ρ : G →* Aut (ambient A))

/-- For a topological group `G`, the affinoid continuity condition holds if
and only if, for every compact analytic domain `D` of the saturation,
every chart section of the domain object of `D` and every `ε > 0`, the
domain test holds for all `g` in a neighbourhood of `1`. -/
theorem isContinuousSemilinearAction_iff_compactChartSectionTests :
    IsContinuousSemilinearAction ρ ↔
      ∀ (D : (sat A).AnalyticDomain), IsCompact D.carrier →
        ∀ (s : ChartSections (domainObject A D)) (ε : ℝ), 0 < ε →
          ∀ᶠ g in 𝓝 (1 : G), IsNearIdentityOnChartSections A D (ρ g) s ε := by
  constructor
  · intro h D hD s ε hε
    filter_upwards [eventually_isNearIdentityOnDomain A ρ h D hD
      (AffinoidTestSections.ofChartSections s) ε hε] with g hg
    exact (isNearIdentityOnChartSections_iff A D (ρ g) s ε).mpr hg
  · intro h
    apply isContinuousSemilinearAction_of_chartDomainTests A ρ
    intro i b ε hε
    let P := (saturatedChartProbe A i).topPresentation
    let s : ChartSections (domainObject A ((sat A).chartDomain i)) :=
      IndexedAffinoidAtlas.ChartSections.ofGreatestChart
        (a := P.presentation.atlas) P.topChart P.top_contains b
    have hs := AffinoidTestSections.ofChartSections_ofGreatestChart P b
    change AffinoidTestSections.ofChartSections s = AffinoidTestSections.ofTopAlgebra P b at hs
    filter_upwards [h ((sat A).chartDomain i) ((sat A).isCompactDomain_chartDomain i).1
      s ε hε] with g hg
    rw [← hs]
    exact (isNearIdentityOnChartSections_iff A ((sat A).chartDomain i) (ρ g) s ε).mp hg

/-- The same criterion with the sections on `D` of the structural section
sheaf of the saturation; the value of that sheaf on `D` is by definition
the chart section ring of the domain object of `D`. -/
theorem isContinuousSemilinearAction_iff_compactStructuralSectionTests :
    IsContinuousSemilinearAction ρ ↔
      ∀ (D : (sat A).AnalyticDomain), IsCompact D.carrier →
        ∀ (s : ((sat A).structuralSectionSheaf.obj.obj (Opposite.op D))) (ε : ℝ), 0 < ε →
          ∀ᶠ g in 𝓝 (1 : G), IsNearIdentityOnChartSections A D (ρ g) s ε :=
  isContinuousSemilinearAction_iff_compactChartSectionTests A ρ

end Langlands.Analytic.SpaceOverField
