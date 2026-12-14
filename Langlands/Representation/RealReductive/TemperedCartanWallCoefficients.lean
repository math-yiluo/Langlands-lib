import Langlands.Representation.RealReductive.SchmidCartanCoefficientTransfer
import Langlands.Representation.RealReductive.TemperedTraceCentralGerms

/-! # Matched Cartan wall coefficients for tempered representations -/

open Langlands.Algebra.HarishChandra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Langlands.Analysis
open Filter TopologicalSpace MeasureTheory Set
open scoped ContDiff Distributions Manifold Topology Classical
open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.HarmonicAnalysis
  Langlands.LinearLieGroup

namespace Langlands.RealReductive
namespace RealReductiveGroup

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
namespace RealCartanRootTriple

variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "Z" => rankOneRootKernel α

local notation "H" => R.cartanSliceSubalgebra h
local notation "W" => rootReflectionGroup H
local notation "K" => R.cartanSliceSubalgebra (P.inverseCayleyCartan (And.left hh))

variable [Fintype (rootReflectionGroup (R.cartanSliceSubalgebra h))]
  (Λ : h →ₗ[ℝ] ℂ)
local notation "ν" => R.cartanSliceForm h Λ
local notation "rate" => P.wallNormalRate ν
local notation "partner" => P.wallPartner hα

/-- The two ray formulas for the indicated coefficient family at a wall. -/
def HasMatchedWallCoefficients (b : R.cartanSubgroup h) (θ : G → ℂ)
    {X : H} (B : SortedWeightBasis H X) (C : WeightBasis H)
    {Y : K} (B' : SortedWeightBasis K Y) (C' : WeightBasis K) (c : W → ℂ) : Prop :=
    HasRayCharacterFormula b P.compactDirection θ
      (P.compactWallDenominator hh B' b (C'.rho Y)) (P.compactRayNumerator ν Finset.univ c) ∧
      ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
        P.splitWallDenominator B b (C.rho X) (z,t) * θ (rankOneRayPoint b P.coroot (z,t)) =
          (Complex.I * rankOneWallDerivative (P.splitWallDenominator B b (C.rho X)) 0 /
            rankOneWallDerivative (P.compactWallDenominator hh B' b (C'.rho Y)) 0) *
          negativeWallSum rate partner c (fun w => wallOrbitWeight α ν w z + (rate w * t : ℝ))

include hb in
set_option maxHeartbeats 1300000 in
theorem HasMatchedWallCoefficients.congr (h₀ : R.zeroGroup = ⊤) (hk : (b : G) ∈ R.maximalCompact)
    {θ Φ : G → ℂ} {X : H} {B : SortedWeightBasis H X} {C : WeightBasis H}
    {Y : K} {B' : SortedWeightBasis K Y} {C' : WeightBasis K} {c : W → ℂ}
    (hc : P.HasMatchedWallCoefficients hh hα Λ b Φ B C B' C' c)
    (he : EqOn Φ θ R.regularSet) : P.HasMatchedWallCoefficients hh hα Λ b θ B C B' C' c := by
  obtain ⟨hcompact, hsplit⟩ := hc
  constructor
  · obtain ⟨r, hr, hreg⟩ := P.exists_regular_compactWallHalfBall hh hα hb h₀
    unfold HasRayCharacterFormula at hcompact ⊢
    filter_upwards [hcompact, Metric.ball_mem_nhds (0 : Z × ℝ) hr] with p hp hball
    intro ht
    have hx : rankOneRayPoint b P.compactDirection p ∈ R.regularSet :=
      hreg (P.compactWallChart hh p) ⟨p, ⟨hball,ht⟩, rfl⟩
    rw [← he hx]
    exact hp ht
  · obtain ⟨r, hr, hreg⟩ := P.exists_regular_splitWallTube hh hb hk h₀ B
    filter_upwards [hsplit, Metric.ball_mem_nhds (0 : Z) hr] with z hz hball
    intro t ht
    have hx : rankOneRayPoint b P.coroot (z,t) ∈ R.regularSet :=
      hreg (P.splitWallChart (z,t)) ⟨(z,t), ⟨hball,ht⟩, rfl⟩
    rw [← he hx]
    exact hz t ht

variable [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

include hb in
set_option maxHeartbeats 1800000 in
theorem exists_matchedWallCoefficients_of_representative
    (hR : R.IsConnectedRealPoints) (h₀ : R.zeroGroup = ⊤) (hk : (b : G) ∈ R.maximalCompact)
    {X : H} (B : SortedWeightBasis H X) (hX : IsRealRegular H X) (C : WeightBasis H)
    {Y : K} (B' : SortedWeightBasis K Y) (hY : IsRealRegular K Y) (C' : WeightBasis K)
    (hν : IsRealCorootRegular ν) {θ : G → ℂ}
    (hθ : R.HasTemperedCentralRepresentative (R.cartanSliceParameterCharacter hh.1 ν) θ) :
    ∃ c, P.HasMatchedWallCoefficients hh hα Λ b θ B C B' C' c := by
  obtain ⟨μ,hμ,hc,D,ev,Φ,hD,hΦ,hclass,he,hg,L,d,hL,hbound⟩ := hθ
  obtain ⟨c,hc₁,hc₂⟩ := P.exists_matchedWallCoefficients hh hα hb Λ hc μ hD hΦ hclass
    hR h₀ hk B hX C B' hY C' hν hg hL hbound
  exact ⟨c, HasMatchedWallCoefficients.congr P hh hα hb Λ h₀ hk ⟨hc₁,hc₂⟩ he⟩

include hb in
set_option maxHeartbeats 1600000 in
/-- The Weyl expansions of a tempered trace at a compact rank-one wall point
have paired coefficients for the compact germ and the whole positive split ray. -/
theorem exists_matchedWallCoefficients_of_tempered
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (hR : R.IsConnectedRealPoints) (h₀ : R.zeroGroup = ⊤) (hk : (b : G) ∈ R.maximalCompact)
    {X : H} (B : SortedWeightBasis H X) (hX : IsRealRegular H X) (C : WeightBasis H)
    {Y : K} (B' : SortedWeightBasis K Y) (hY : IsRealRegular K Y) (C' : WeightBasis K)
    (hν : IsRealCorootRegular ν) {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
    {π : HilbertRepresentation G} {Θ : R.zeroGroup → ℂ}
    (hirr : π.IsIrreducible) (ht : IsTempered R π μ) (hΘ : IsRegularCharacterFunction π 1 μ Θ)
    (hχ : HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet)
      (R.cartanSliceParameterCharacter hh.1 ν)) :
    ∃ c, P.HasMatchedWallCoefficients hh hα Λ b (Θ ∘ (R.fullSliceEquiv h₀).symm) B C B' C' c :=
  P.exists_matchedWallCoefficients_of_representative hh hα hb Λ hR h₀ hk B hX C B' hY C' hν
    (R.hasTemperedCentralRepresentative_of_trace (connectedRealPointsInnerType 𝔸 G R hR) h₀
      hirr ht hΘ _ hχ)

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
