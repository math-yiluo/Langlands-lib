import Langlands.Representation.RealReductive.RealCartanRankOneRegular
import Langlands.Representation.RealReductive.RealCartanRankOneSliceClass
import Langlands.Representation.Archimedean.ExponentialSliceIntegral

/-! # Normal derivatives at a rank-one wall from the group Casimir equation -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Langlands.Analysis
open TopologicalSpace MeasureTheory Set
open scoped ContDiff Distributions Manifold Topology
open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.HarmonicAnalysis
  Langlands.LinearLieGroup

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "𝓘R" => 𝓘(ℝ, R.lieAlgebra)
local notation "HC" => IsHarishChandraClass (G := G) 𝓘R
local notation "IsSplit(" a ")" => IsCompl (LinearMap.range (conjugationDifference 𝓘R a))
  (LinearMap.ker (conjugationDifference 𝓘R a))

private abbrev fixedTangentModule (a : G) : Submodule ℝ R.lieAlgebra :=
  (realAdjointFixedSubalgebra 𝓘R a).toSubmodule

local notation "K(" a ")" => fixedTangentModule (R := R) a
variable [T2Space G]
local notation "Params(" a ")" => (LinearMap.range (conjugationDifference 𝓘R a)) × K(a)
namespace RealCartanRootTriple

variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "Z" => rankOneRootKernel α
local notation "Coord(" hc "," ha ")" => (P.rankOneExponentialSliceCoordinates hh hα hb hc ha)
local notation "a₀" => (b : G)
open private restrictOpen_quadraticEigen from
  Langlands.Representation.Archimedean.HarishChandraExponentialSliceFactorUniqueness

/-- The numerators of the weighted regular representative on the positive
split and compact rays near a rank-one wall. -/
def HasWeightedCartanRayNumerators (hc : HC) (ha : IsSplit(a₀))
    (L : Params(a₀) ≃L[ℝ] R.lieAlgebra) (θ : G → ℂ) (F N : Z × ℝ → ℂ) : Prop :=
  ∀ᶠ p in 𝓝 (0 : Z × ℝ), p.2 ≠ 0 →
    Real.sqrt |p.2| • weightedSliceValue (R := R) a₀ L θ
      (Coord(hc, ha) (p.1, rankOneCartanRay p.2)) =
      (if 0 < p.2 then F else N) (p.1, Real.sqrt |p.2|)

set_option maxHeartbeats 3200000 in
/-- For an invariant Casimir eigendistribution with smooth regular class function
representative there is a chart normalization in which any smooth extensions
of the two weighted numerators have matching first normal derivatives. -/
theorem exists_matchingCartanRayDerivatives_of_casimir
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hc : HC) (ha : IsSplit(a₀)) (μ : Measure G) [μ.IsHaarMeasure]
    {D : ManifoldTestFunction 𝓘R G →ₗ[ℂ] ℂ} {ev : ℂ}
    (hD : IsHarishChandraCasimirEigenDistribution 𝓘R hc D ev)
    {θ : G → ℂ} (hθ : IsSmoothHaarRepresentativeOn 𝓘R μ D {g | IsHarishChandraRegular 𝓘R g} θ)
    (hclass : ∀ x y, IsConj x y → θ x = θ y) :
    ∃ L : Params(a₀) ≃L[ℝ] R.lieAlgebra, ∀ F N : Z × ℝ → ℂ,
      ContDiff ℝ ∞ F → ContDiff ℝ ∞ N →
      P.HasWeightedCartanRayNumerators hh hα hb hc ha L θ F N →
      ∀ᶠ z in 𝓝 (0 : Z), rankOneWallDerivative F z = rankOneWallDerivative N z := by
  let : MeasurableSpace Z := borel _
  let : BorelSpace Z := ⟨rfl⟩
  let : MeasurableSpace K(a₀) := borel _
  let : BorelSpace K(a₀) := ⟨rfl⟩
  let ν : Measure Z := Measure.addHaar
  let B := (rankOneNullOrbitModel Z).trans (Coord(hc, ha))
  let σ := ((ν.prod volume).prod volume).map B
  have : σ.IsAddHaarMeasure := B.isAddHaarMeasure_map _
  obtain ⟨L, U, T, hU, hT, hval⟩ := hD.exists_regularExponentialSliceIntegral 𝓘R hc μ a₀ ha σ hθ hclass
  refine ⟨L, fun F N hF hN hray => ?_⟩
  have hreg : ∀ᶠ X : K(a₀) in 𝓝 0, (rankOneSliceProjection (Coord(hc, ha)) X).2 ≠ 0 →
      X ∈ regularExponentialSlice 𝓘R a₀ :=
    P.eventually_regular_rankOneExponentialSlice hh hα hb hc μ ha
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((show ∀ᶠ X in 𝓝 0, X ∈ U from U.isOpen.mem_nhds hU).and hreg)
  let V : Opens K(a₀) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  have hV : V ≤ U := fun _ h => (hball h).1
  have hT' := restrictOpen_quadraticEigen 𝓘R hc a₀ hV hT
  refine P.eventually_rankOneWallDerivative_eq_of_cartanRay hh hα hb ν hc ha L hclass
    (Metric.mem_ball_self hr : (0 : K(a₀)) ∈ V) hT' ?_ hF hN hray
  intro f hf
  let j : 𝓓(V, ℝ) →L[ℝ] 𝓓(U, ℝ) := TestFunction.monoCLM ℝ
  have hj : (j f : K(a₀) → ℝ) = f := by simp [j, hV]
  have hs : tsupport (j f) ⊆ regularExponentialSlice 𝓘R a₀ := by
    rw [hj]
    exact fun X hX => (hball (f.tsupport_subset hX)).2 (hf hX).2
  change T (j f) = _
  rw [hval (j f) hs, hj]
  rfl

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
