import Langlands.Representation.RealReductive.RealCartanWallOrbit
import Langlands.Representation.RealReductive.SchmidSplitCartanMatching
import Langlands.Representation.RealReductive.InnerTypeConnectedProof

/-! # Real normal rates and Weyl expansion on a split tube -/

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

open private pull from Langlands.Algebra.HarishChandra.RegularReflectionOrbit

local notation "H" => R.cartanSliceSubalgebra h
local notation "W" => rootReflectionGroup H
local notation "e" => LieEquiv.toLinearEquiv (R.cartanSliceEquiv h)

variable (ν : R.cartanSliceSubalgebra h →ₗ[ℂ] ℂ)

/-- The real normal rate of a Weyl translate on the split ray. -/
def wallNormalRate (w : W) : ℝ := (P.wallNormalExponent ν w).re

include hh hα in
theorem wallNormalRate_coe (hr : ∀ i : ReflectionRoot H, (ν i.coroot).im = 0) (w : W) :
    (P.wallNormalRate ν w : ℂ) = P.wallNormalExponent ν w := by
  obtain ⟨j,hj,-⟩ := pull (P.wallReflectionRoot hα)
    (R.isSplitCartan_cartanSliceSubalgebra h hh.1) w⁻¹
  have he : P.wallNormalExponent ν w = ν j.coroot := hj ν
  exact Complex.ext rfl (by rw [Complex.ofReal_im, he, hr])

theorem wallNormalRate_partner (w : W) :
    P.wallNormalRate ν (P.wallPartner hα w) = -P.wallNormalRate ν w := by
  rw [wallNormalRate, P.wallNormalExponent_partner hα, Complex.neg_re]
  rfl

include hh hα in
theorem wallNormalRate_ne_zero (hr : ∀ i : ReflectionRoot H, (ν i.coroot).im = 0)
    (hν : Function.Injective fun w : W => w.val ν) (w : W) : P.wallNormalRate ν w ≠ 0 := by
  rw [← Complex.ofReal_ne_zero, P.wallNormalRate_coe hh hα ν hr]
  exact P.wallNormalExponent_ne_zero hα ν hν w

include hh hα in
theorem splitWallChart_rate (hr : ∀ i : ReflectionRoot H, (ν i.coroot).im = 0)
    (w : W) (z : Z) (t : ℝ) :
    cartanSliceWeylRate e ν w (P.splitWallChart (z,t)) =
      wallOrbitWeight α ν w z + (P.wallNormalRate ν w * t : ℝ) := by
  rw [splitWallChart_apply, map_add, map_smul, Complex.real_smul,
    Complex.ofReal_mul, P.wallNormalRate_coe hh hα ν hr, mul_comm]
  rfl

variable [T2Space G] [Fintype (rootReflectionGroup (R.cartanSliceSubalgebra h))]

include hh hα hb in
set_option maxHeartbeats 1300000 in
theorem exists_splitWallRaySum (hR : R.IsConnectedRealPoints) (h₀ : R.zeroGroup = ⊤)
    (hk : (b : G) ∈ R.maximalCompact)
    {X : H} (B : SortedWeightBasis H X) (hX : IsRealRegular H X) (C : WeightBasis H)
    (θ : G → ℂ) (hν : Function.Injective fun w : W => w.val ν)
    (hr : ∀ i : ReflectionRoot H, (ν i.coroot).im = 0)
    (hθ : HasRegularEigenfunctionGerms θ
      (highestWeightVermaCentralCharacter (R.isSplitCartan_cartanSliceSubalgebra h hh.1)
        hX (ν - C.rho X))) :
    ∃ c : W → ℂ, ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      P.splitWallDenominator B b (C.rho X) (z,t) * θ (rankOneRayPoint b P.coroot (z,t)) =
        schmidSplitCartanExpansion (P.wallNormalRate ν) (fun w y => wallOrbitWeight α ν w y) c z t := by
  obtain ⟨c,hc⟩ := P.exists_splitWallExpansion hh hb hk (connectedRealPointsInnerType 𝔸 G R hR)
    h₀ B hX C θ ν hν hθ
  refine ⟨c, ?_⟩
  filter_upwards [hc] with z hz
  intro t ht
  rw [hz t ht, finsum_eq_sum_of_fintype]
  simp only [schmidSplitCartanExpansion, P.splitWallChart_rate hh hα ν hr]

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
