import Langlands.Geometry.Analytic.LocalizedChartTransport
import Langlands.Geometry.Analytic.LocalizedCompactNeighborhoods
import Langlands.Geometry.Analytic.SemilinearAffinoidProbeNormalization

/-! # Compact-domain stabilizers and point continuity of semilinear actions -/

noncomputable section

open CategoryTheory Filter Set
open scoped Pointwise Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

universe u v z

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField
open CompatibleAtlasPresentation (localizationFunctor localizedObjectEquiv saturationFunctor)
open SemilinearAffinoidProbe

variable {X : SpaceOverField.{u, v}} {G : Type z} [Group G]

private theorem continuous_smul_of_invariant_neighbourhoods
    [TopologicalSpace G] [IsTopologicalGroup G]
    {T : Type*} [TopologicalSpace T] [MulAction G T] [ContinuousConstSMul G T]
    (h : ∀ (x : T) (U : Set T), U ∈ 𝓝 x → ∃ V ∈ 𝓝 x, V ⊆ U ∧
      ∀ᶠ k in 𝓝 (1 : G), k • V = V) :
    Continuous (fun p : G × T => p.1 • p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨g, x⟩
  apply tendsto_def.2
  intro U hU
  have hp : (fun y => g • y) ⁻¹' U ∈ 𝓝 x :=
    (continuous_const_smul g).continuousAt.preimage_mem_nhds hU
  obtain ⟨V, hV, hVU, hfix⟩ := h x _ hp
  have hcont : Continuous (fun p : G × T => g⁻¹ * p.1) :=
    continuous_const.mul continuous_fst
  have ht : Tendsto (fun p : G × T => g⁻¹ * p.1) (𝓝 (g, x)) (𝓝 (1 : G)) := by
    simpa only [ContinuousAt, inv_mul_cancel] using hcont.continuousAt (x := (g, x))
  have hx : ∀ᶠ p : G × T in 𝓝 (g, x), p.2 ∈ V :=
    continuous_snd.continuousAt.eventually hV
  filter_upwards [ht.eventually hfix, hx] with ⟨k, y⟩ hk hy
  have hy' : (g⁻¹ * k) • y ∈ V := hk ▸ Set.smul_mem_smul_set hy
  have hz : g • ((g⁻¹ * k) • y) ∈ U := hVU hy'
  change k • y ∈ U
  simpa only [smul_smul, mul_inv_cancel_left] using hz

/-- The action on the underlying analytic points, including the scalar
projection of each semilinear automorphism. -/
@[instance_reducible]
def pointAction (ρ : G →* Aut X) : MulAction G (underlyingSpaceFunctor.obj X) where
  smul g x := underlyingMap (ρ g).asIso.hom x
  one_smul x := by
    change underlyingSpaceFunctor.map (ρ 1).asIso.hom x = x
    rw [map_one]
    exact congrArg (fun f : underlyingSpaceFunctor.obj X ⟶ underlyingSpaceFunctor.obj X => f x)
      (CategoryTheory.Functor.map_id underlyingSpaceFunctor X)
  mul_smul g h x := by
    change underlyingSpaceFunctor.map (ρ (g * h)).asIso.hom x =
      underlyingSpaceFunctor.map (ρ g).asIso.hom (underlyingSpaceFunctor.map (ρ h).asIso.hom x)
    rw [map_mul]
    change underlyingSpaceFunctor.map ((ρ h).asIso.hom ≫ (ρ g).asIso.hom) x = _
    rw [Functor.map_comp]
    rfl

variable {K : CompleteUltrametricField.{u}} (A : K.CompatibleCategory.{u, v})

local notation "Q" => localizationFunctor (K := K.carrier)
local notation "S" => (saturationFunctor.obj A)

private abbrev analyticObject : SpaceOverField.{u, v} := withField K ((Q).obj A)

private abbrev analyticPoints : TopCat.{max u v} :=
  underlyingSpaceFunctor.obj (analyticObject A)

local notation "P" => analyticPoints A

private theorem range_saturatedChartProbe (i : (S).presentation.atlas.Index) :
    range (underlyingMap (saturatedChartProbe A i).arrow) = range ((S).presentation.atlas.chart i) :=
  range_underlyingMap_saturatedChartProbe A i

variable [TopologicalSpace G] (ρ : G →* Aut (analyticObject A))
  (hρ : IsContinuousSemilinearAction ρ)

include hρ

private theorem eventually_preserves_chart (i : (S).presentation.atlas.Index) :
    ∀ᶠ g in 𝓝 (1 : G),
      underlyingMap (ρ g).asIso.hom '' (range ((S).presentation.atlas.chart i) : Set (P)) =
        range ((S).presentation.atlas.chart i) := by
  let U : SemilinearAffinoidProbe (analyticObject A) := saturatedChartProbe A i
  filter_upwards [hρ U 0 1 zero_lt_one] with g hg
  have hi : range (underlyingMap U.arrow) = range ((S).presentation.atlas.chart i) :=
    range_saturatedChartProbe A i
  have hfix := U.image_eq_of_isNearIdentity hg
  rw [hi] at hfix
  exact hfix

private theorem eventually_preserves_chartUnion (C : Set (Set (P))) (hC : C.Finite)
    (hcharts : ∀ V ∈ C, ∃ i : (S).presentation.atlas.Index,
      range ((S).presentation.atlas.chart i) = V) :
    ∀ᶠ g in 𝓝 (1 : G), underlyingMap (ρ g).asIso.hom '' (⋃₀ C) = ⋃₀ C := by
  have hfix : ∀ᶠ g in 𝓝 (1 : G), ∀ V ∈ C, underlyingMap (ρ g).asIso.hom '' V = V :=
    hC.eventually_all.2 fun V hV => by
      obtain ⟨i, rfl⟩ := hcharts V hV
      exact eventually_preserves_chart A ρ hρ i
  filter_upwards [hfix] with g hg
  rw [image_sUnion, (image_congr hg).trans (image_id C)]

/-- Every compact analytic domain has an identity neighbourhood preserving
it setwise. Finite chart coverage reduces this to the zero-function probes. -/
theorem eventually_preserves_compactDomain (D : (S).AnalyticDomain) (hD : IsCompact D.carrier) :
    ∀ᶠ g in 𝓝 (1 : G), underlyingMap (ρ g).asIso.hom '' D.carrier = D.carrier := by
  obtain ⟨C, hC, hcharts, hcover⟩ := (S).exists_finite_charts_of_isCompact D hD
  have he : ⋃₀ C = D.carrier :=
    (sUnion_subset fun V hV => (hcharts V hV).choose_spec.2).antisymm hcover
  rw [← he]
  exact eventually_preserves_chartUnion A ρ hρ C hC fun V hV =>
    ⟨(hcharts V hV).choose, (hcharts V hV).choose_spec.1⟩

variable [IsTopologicalGroup G]

/-- The full setwise stabilizer of a compact analytic domain is an open
subgroup of the operator group. -/
def compactDomainOpenStabilizer (D : (S).AnalyticDomain) (hD : IsCompact D.carrier) :
    OpenSubgroup G := by
  letI : MulAction G (P) := pointAction ρ
  let U : Set (P) := D.carrier
  let H := MulAction.stabilizer (α := Set (P)) G U
  exact ⟨H, H.isOpen_of_mem_nhds (g := (1 : G)) (eventually_preserves_compactDomain A ρ hρ D hD)⟩

theorem mem_compactDomainOpenStabilizer
    (D : (S).AnalyticDomain) (hD : IsCompact D.carrier) (g : G) :
    g ∈ compactDomainOpenStabilizer A ρ hρ D hD ↔
      underlyingMap (ρ g).asIso.hom '' D.carrier = D.carrier :=
  Iff.rfl

/-- The affinoid continuity tests imply joint continuity on analytic points. -/
private theorem continuous_pointAction_of_presentation :
    Continuous (fun p : G × (P) =>
      underlyingMap (ρ p.1).asIso.hom p.2) := by
  let : MulAction G (P) := pointAction ρ
  let : ContinuousConstSMul G (P) :=
    ⟨fun g => (underlyingMap (ρ g).asIso.hom).hom.continuous⟩
  change Continuous (fun p : G × (P) => p.1 • p.2)
  apply continuous_smul_of_invariant_neighbourhoods
  intro x U hU
  let a := (S).presentation.atlas
  obtain ⟨I, hI, hsub, hN⟩ := (S).hasAllLocalDomains.exists_finite_chart_nhds_subset a x U hU
  refine ⟨⋃ i ∈ I, range (a.chart i), hN, iUnion₂_subset fun i hi => (hsub i hi).2, ?_⟩
  have hfix := eventually_preserves_chartUnion A ρ hρ
    ((fun i => range (a.chart i)) '' I) (hI.image _)
    (fun V ⟨i, _, hi⟩ => ⟨i, hi⟩)
  rw [sUnion_image] at hfix
  exact hfix

omit hρ in
/-- A continuous semilinear action is jointly continuous on the underlying
analytic space. -/
theorem continuous_pointAction {σ : G →* Aut X} (hσ : IsContinuousSemilinearAction σ) :
    Continuous (fun p : G × underlyingSpaceFunctor.obj X =>
      underlyingMap (σ p.1).asIso.hom p.2) :=
  continuous_pointAction_of_presentation
    ((localizedObjectEquiv (K := X.field.carrier)).symm X.space) σ hσ

end Langlands.Analytic.SpaceOverField
