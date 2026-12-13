import Langlands.Representation.Archimedean.HarishChandraExponentialSliceInfinitesimal
import Langlands.Representation.Archimedean.RankOneNullOrbitDescent
import Langlands.Representation.RealReductive.RealCartanRankOneQuadratic

/-! # The distribution on the null quotient of the real rank-one slice -/

set_option autoImplicit false

noncomputable section

open TopologicalSpace MeasureTheory
open scoped ContDiff Distributions Manifold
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

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "HC" => IsHarishChandraClass (G := G) I
local notation "IsSplit(" a ")" => IsCompl (LinearMap.range (conjugationDifference I a))
  (LinearMap.ker (conjugationDifference I a))

private abbrev fixedTangentModule (a : G) : Submodule ℝ R.lieAlgebra :=
  (realAdjointFixedSubalgebra I a).toSubmodule

local notation "K(" a ")" => fixedTangentModule (R := R) a

private def fixedTangentAdjoint (a : G) : K(a) →L[ℝ] K(a) →L[ℝ] K(a) :=
  let L : K(a) →ₗ[ℝ] K(a) →ₗ[ℝ] K(a) :=
    (LieAlgebra.ad ℝ (realAdjointFixedSubalgebra I a)).toLinearMap
  L.toContinuousBilinearMap

private theorem fixedTangentAdjoint_eq (a : G) (ha : IsSplit(a)) :
    ⇑(fixedTangentAdjoint (R := R) a) = exponentialSliceFixedAdjointField I a ha := by
  funext X
  apply ContinuousLinearMap.ext
  intro Y
  exact (exponentialSliceFixedAdjointField_apply I a ha X Y).symm

namespace RealCartanRootTriple

variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "Z" => rankOneRootKernel α
local notation "H₀" => P.rankOneWallCoroot (b := b)
local notation "E₀" => P.rankOneWallPositive hh hα hb
local notation "F₀" => P.rankOneWallNegative hh hα hb
local notation "e" => R.expChartFixedLieEquiv (b : G)
local notation "j" => rankOneRootKernelInclusion (α := α) (b := b)
local notation "Coord(" hc "," ha ")" => (P.rankOneExponentialSliceCoordinates hh hα hb hc ha)

private theorem rankOneCoordinates_lie_coroot (hc : HC) (ha : IsSplit((b : G)))
    (z : Z) (u v y : ℝ) :
    fixedTangentAdjoint (R := R) (b : G) (e H₀) (Coord(hc, ha) (z, ![u, v, y])) =
      Coord(hc, ha) (0, ![2 * u, -2 * v, 0]) := by
  rw [P.rankOneExponentialSliceCoordinates_apply hh hα hb hc ha,
    P.rankOneExponentialSliceCoordinates_apply hh hα hb hc ha]
  change ⁅e H₀, e (j z + (u • E₀ + v • F₀ + y • H₀))⁆ =
    e (j 0 + ((2 * u) • E₀ + (-2 * v) • F₀ + (0 : ℝ) • H₀))
  rw [← LieEquiv.map_lie]
  apply congrArg (⇑(e))
  have hz : ⁅H₀, j z⁆ = 0 := by
    rw [← lie_skew, P.rankOneRootKernelInclusion_lie_eq_zero hh hα hb, neg_zero]
  let t := P.rankOneWallIsSl2Triple hh hα hb
  simp [lie_add, lie_smul, hz, t.lie_h_e_smul ℝ, t.lie_lie_smul_f ℝ, smul_smul, mul_comm]

private theorem rankOneCoordinates_lie_negative (hc : HC) (ha : IsSplit((b : G)))
    (z : Z) (u v y : ℝ) :
    fixedTangentAdjoint (R := R) (b : G) (e F₀) (Coord(hc, ha) (z, ![u, v, y])) =
      Coord(hc, ha) (0, ![0, 2 * y, -u]) := by
  rw [P.rankOneExponentialSliceCoordinates_apply hh hα hb hc ha,
    P.rankOneExponentialSliceCoordinates_apply hh hα hb hc ha]
  change ⁅e F₀, e (j z + (u • E₀ + v • F₀ + y • H₀))⁆ =
    e (j 0 + ((0 : ℝ) • E₀ + (2 * y) • F₀ + (-u) • H₀))
  rw [← LieEquiv.map_lie]
  apply congrArg (⇑(e))
  have hz : ⁅F₀, j z⁆ = 0 := by
    rw [← lie_skew, P.rankOneRootKernelInclusion_lie_eq_zero hh hα hb, neg_zero]
  let t := P.rankOneWallIsSl2Triple hh hα hb
  have he : ⁅F₀, E₀⁆ = -H₀ := by rw [← lie_skew, t.lie_e_f]
  have hf : ⁅F₀, H₀⁆ = (2 : ℝ) • F₀ := by
    rw [← lie_skew, t.lie_lie_smul_f ℝ, neg_neg]
  simp [lie_add, lie_smul, hz, he, hf, smul_smul, mul_comm, add_comm]

/-- The orbit chart of the fixed exponential slice at a single real root wall. -/
def rankOneExponentialSliceOrbitChart (hc : HC) (ha : IsSplit((b : G))) (Ω : Opens K((b : G))) :
    OpenPartialHomeomorph ((Z × ℝ) × (Fin 2 → ℝ)) K((b : G)) :=
  rankOneNullOrbitChart (Coord(hc, ha)) Ω

set_option maxHeartbeats 1000000 in
/-- The infinitesimally invariant slice distribution at a rank-one wall descends
locally to a distribution in the common Cartan kernel and the quadratic invariant. -/
theorem exists_rankOneExponentialSliceOrbitFactor (hc : HC) (ha : IsSplit((b : G)))
    {Ω : Opens K((b : G))} {D : 𝓓'(Ω, ℂ)}
    (hD : IsInvariantUnderLinearFields (exponentialSliceFixedAdjointField I (b : G) ha) D)
    {U : Opens (Z × ℝ)} {l r : ℝ} (hlr : l < r)
    (hbox : productTestDomain U (openIntervalBox 2 l r) ≤
      chartSource (P.rankOneExponentialSliceOrbitChart hh hα hb hc ha Ω)) :
    ∃ S : 𝓓'(U, ℂ), ∀ f,
      jacobianNormalizedOpenChartDistribution (contDiffOn_rankOneNullOrbitChart (Coord(hc, ha)) Ω)
        ((contDiff_rankOneNullOrbitChart_symm (Coord(hc, ha)) Ω).contDiffOn)
        ((rankOneNullOrbitModel Z).trans (Coord(hc, ha))) hbox
        (rankOneNullOrbitChart_target_subset (Coord(hc, ha)) Ω) D f =
      S (productFiberIntegralTest volume f) := by
  rw [← fixedTangentAdjoint_eq (R := R) (b : G) ha] at hD
  exact exists_rankOneNullOrbitFactor hD (P.rankOneCoordinates_lie_coroot hh hα hb hc ha)
    (P.rankOneCoordinates_lie_negative hh hα hb hc ha) hlr hbox

end RealCartanRootTriple

end Langlands.RealReductive.RealReductiveGroup
