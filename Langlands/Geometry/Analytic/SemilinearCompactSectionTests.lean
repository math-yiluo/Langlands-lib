import Langlands.Geometry.Analytic.AffinoidTestSectionValues
import Langlands.Geometry.Analytic.SemilinearCompactDomainAction

/-! # Domain tests on compatible sections and the affinoid function tests -/

noncomputable section

open CategoryTheory Filter Set
open scoped Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v z

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField
open CompatibleAtlasPresentation (localizationFunctor saturationFunctor)
open SemilinearAffinoidProbe
open AffinoidTestSections

variable {K : CompleteUltrametricField.{u}} (A : K.CompatibleCategory.{u, v})

local notation "Q" => localizationFunctor (K := K.carrier)

private abbrev sat : SaturatedAtlasPresentation.{u, max u v, max u v} K := saturationFunctor.obj A
private abbrev ambient : SpaceOverField.{u, v} := withField K ((Q).obj A)

private theorem bound_pullback_sub_chart (i : (sat A).presentation.atlas.Index)
    (s : AffinoidTestSections (ambient A)) (σ : Aut (ambient A)) (ε : ℝ)
    (h : (saturatedChartProbe A i).IsNearIdentity σ (eval (saturatedChartTest A i) s) ε) :
    ∀ x : BanachSpectrum ((sat A).presentation.atlas.algebra i),
      x (eval (saturatedChartTest A i) (pullback σ.asIso.hom s - s)) ≤ ε := by
  let U := saturatedChartProbe A i
  let P := saturatedChartTest A i
  obtain ⟨b, hb, hbound⟩ := U.boundedPullback_of_isNearIdentity h
  let T : AffinoidTest (ambient A) := ⟨K, U.topPresentation, U.arrow ≫ σ.asIso.hom⟩
  let f : T.Hom P := ⟨b.asIso.hom, hb⟩
  have he := eval_comp T P f s
  let r : U.algebra := eval P s
  let t : U.algebra := eval T s
  change U.boundedPullback b.asIso.hom r = t at he
  intro x
  change x (eval P (pullback σ.asIso.hom s - s)) ≤ ε
  rw [map_sub]
  change x (t - r) ≤ ε
  rw [← he]
  exact hbound x

variable {G : Type z} [Group G] [TopologicalSpace G]
  (ρ : G →* Aut (ambient A)) (hρ : IsContinuousSemilinearAction ρ)

include hρ in
/-- When the space of `A` is compact and the action satisfies the affinoid
function tests, the pointwise bound for the displacement of a compatible
section holds at every point for all `g` near `1`. -/
theorem eventually_absoluteValue_pullback_sub
    (hA : IsCompact (univ : Set A.presentation.space))
    (s : AffinoidTestSections (ambient A)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 (1 : G), ∀ x : A.presentation.space,
      absoluteValue A (pullback (ρ g).asIso.hom s - s) x ≤ ε := by
  let a := (sat A).presentation.atlas
  obtain ⟨C, hC, hsub, hcov⟩ := a.isNet_chartFamily.1.exists_finite_cover_of_isCompact hA
  have hi : ∀ W ∈ C, ∃ i : a.Index, range (a.chart i) = W := fun W hW => hsub hW
  choose i hi using hi
  let index (W : C) : a.Index := i W.val W.property
  let : Finite C := hC
  have htests : ∀ᶠ g in 𝓝 (1 : G), ∀ W : C,
      (saturatedChartProbe A (index W)).IsNearIdentity (ρ g)
        (eval (saturatedChartTest A (index W)) s) ε :=
    Filter.eventually_all.2 fun W => hρ (saturatedChartProbe A (index W))
      (eval (saturatedChartTest A (index W)) s) ε hε
  filter_upwards [htests] with g hg
  apply absoluteValue_le_of_chartCover A _ index
  · intro x
    obtain ⟨W, hW, hxW⟩ := mem_sUnion.mp (hcov (mem_univ x))
    exact ⟨⟨W, hW⟩, (hi W hW).symm ▸ hxW⟩
  · intro k
    exact bound_pullback_sub_chart A (index k) s (ρ g) ε (hg k)

variable (D : (sat A).AnalyticDomain)

private abbrev domainObject : SpaceOverField.{u, v} :=
  withField K ((Q).obj (semilinearDomainAtlas A D))

/-- A function test on an analytic domain `D`, not assumed compact, for a
compatible section on the domain object. It requires an automorphism of the
domain object covering `σ` through the domain arrow and the same bound for
the displacement of the section at every point of the domain. -/
def IsNearIdentityOnDomain (σ : Aut (ambient A)) (s : AffinoidTestSections (domainObject A D))
    (ε : ℝ) : Prop :=
  ∃ a : Aut (domainObject A D),
    a.asIso.hom ≫ semilinearDomainArrow A D = semilinearDomainArrow A D ≫ σ.asIso.hom ∧
    ∀ x : (semilinearDomainAtlas A D).presentation.space,
      absoluteValue (semilinearDomainAtlas A D) (pullback a.asIso.hom s - s) x ≤ ε

variable [IsTopologicalGroup G]

include hρ in
/-- For a topological group, an action satisfying the affinoid function
tests and a compact analytic domain, the domain test on a compatible section
holds for all `g` near `1`. The proof uses the action of the open stabilizer
on the domain. -/
theorem eventually_isNearIdentityOnDomain
    (hD : IsCompact D.carrier) (s : AffinoidTestSections (domainObject A D))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 (1 : G), IsNearIdentityOnDomain A D (ρ g) s ε := by
  let H := compactDomainOpenStabilizer A ρ hρ D hD
  let τ := compactDomainAction A D ρ hρ hD
  let : CompactSpace D.carrier := isCompact_iff_compactSpace.mp hD
  have hu : IsCompact (univ : Set (semilinearDomainAtlas A D).presentation.space) :=
    (isCompact_univ : IsCompact (univ : Set D.carrier))
  have ht := eventually_absoluteValue_pullback_sub (semilinearDomainAtlas A D) τ
    (isContinuousSemilinearAction_compactDomainAction A D ρ hρ hD) hu s ε hε
  have hn := H.isOpen.isOpenMap_subtype_val.image_mem_nhds ht
  apply Filter.mem_of_superset hn
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨τ g, compactDomainAction_comm A D ρ hρ hD g, hg⟩

private theorem semilinearDomainArrow_chart (i : (sat A).presentation.atlas.Index) :
    semilinearDomainArrow A ((sat A).chartDomain i) = (saturatedChartProbe A i).arrow := by
  let E := CompatibleAtlasPresentation.localizedSaturationFunctor (K := K.carrier)
  let F := fixedFieldAnalyticInclusion K
  change F.map _ = F.map _
  apply congrArg F.map
  apply E.map_injective
  rw [map_semilinearDomainInclusion, ← saturatedChartProbeComparison_hom_comp]
  exact SaturatedAtlasPresentation.localizationFunctor.map_comp _ _

private theorem isNearIdentity_of_chartDomainTest
    (i : (sat A).presentation.atlas.Index) (σ : Aut (ambient A))
    (b : (saturatedChartProbe A i).algebra) (ε : ℝ)
    (h : IsNearIdentityOnDomain A ((sat A).chartDomain i) σ
      (ofTopAlgebra (saturatedChartProbe A i).topPresentation b) ε) :
    (saturatedChartProbe A i).IsNearIdentity σ b ε := by
  let U := saturatedChartProbe A i
  obtain ⟨a, ha, hb⟩ := h
  rw [semilinearDomainArrow_chart A i] at ha
  apply U.isNearIdentity_of_boundedPullback a ha
  intro x
  have hbound := hb (U.atlas.presentation.atlas.chart U.chart x)
  let f : U.topPresentation.overField ⟶ U.topPresentation.overField := a.asIso.hom
  change absoluteValue U.atlas
    (pullback f (ofTopAlgebra U.topPresentation b) - ofTopAlgebra U.topPresentation b)
    (U.atlas.presentation.atlas.chart U.chart x) ≤ ε at hbound
  rw [pullback_ofTopAlgebra, ← map_sub (ofTopAlgebra U.topPresentation)] at hbound
  exact (absoluteValue_ofTopAlgebra U.topPresentation
    (U.boundedPullback a.asIso.hom b - b) x) ▸ hbound

omit hρ [IsTopologicalGroup G] in
/-- If the domain tests on the chart domains of the saturated atlas hold
near `1` for the sections associated with all elements of the chart
algebras, then the action satisfies the affinoid function tests. -/
theorem isContinuousSemilinearAction_of_chartDomainTests
    (h : ∀ (i : (sat A).presentation.atlas.Index) (b : (saturatedChartProbe A i).algebra)
      (ε : ℝ), 0 < ε → ∀ᶠ g in 𝓝 (1 : G),
        IsNearIdentityOnDomain A ((sat A).chartDomain i) (ρ g)
          (ofTopAlgebra (saturatedChartProbe A i).topPresentation b) ε) :
    IsContinuousSemilinearAction ρ := by
  intro U s ε hε
  obtain ⟨i, b, hb⟩ := exists_iso_saturatedChartProbe A U
  let V := saturatedChartProbe A i
  let e := (fixedFieldAnalyticInclusion K).mapIso b
  let t := V.topPresentation.fieldChangingPullback U.topPresentation e.inv s
  filter_upwards [h i t ε hε] with g hg
  have hv := isNearIdentity_of_chartDomainTest A i (ρ g) t ε hg
  have he : e.hom ≫ V.arrow ≫ 𝟙 (ambient A) = U.arrow :=
    (Category.assoc _ _ _).symm.trans ((Category.comp_id _).trans hb)
  exact U.isNearIdentity_of_intertwiningIso V e (𝟙 _) he (ρ g) (ρ g)
    ((Category.id_comp _).trans (Category.comp_id _).symm) s hv

omit hρ in
/-- For a topological group, the affinoid function tests are equivalent to
the domain tests near `1` on all compact analytic domains of the saturated
presentation and all compatible sections on their domain objects. -/
theorem isContinuousSemilinearAction_iff_compactSectionTests :
    IsContinuousSemilinearAction ρ ↔
      ∀ (D : (sat A).AnalyticDomain), IsCompact D.carrier →
        ∀ (s : AffinoidTestSections (domainObject A D)) (ε : ℝ), 0 < ε →
          ∀ᶠ g in 𝓝 (1 : G), IsNearIdentityOnDomain A D (ρ g) s ε := by
  constructor
  · intro h D hD s ε hε
    exact eventually_isNearIdentityOnDomain A ρ h D hD s ε hε
  · intro h
    apply isContinuousSemilinearAction_of_chartDomainTests A ρ
    intro i b ε hε
    exact h ((sat A).chartDomain i) ((sat A).isCompactDomain_chartDomain i).1
      (ofTopAlgebra (saturatedChartProbe A i).topPresentation b) ε hε

end Langlands.Analytic.SpaceOverField
