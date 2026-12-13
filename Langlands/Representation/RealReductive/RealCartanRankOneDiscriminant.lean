import Langlands.Representation.RealReductive.RankOneAdjointMatrix
import Langlands.Representation.RealReductive.RealCartanRankOneQuadratic
import Langlands.Representation.RealReductive.CartanCompactRegularTrace
import Langlands.Representation.RealReductive.WeylDiscriminantRank
import Langlands.Representation.Archimedean.HarishChandraExponentialSliceDiscriminant
import Langlands.Representation.Archimedean.HarishChandraExponentialSliceWeighted

/-! # The Weyl discriminant in rank-one wall coordinates -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Langlands.Analysis Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped ContDiff Manifold

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "Fixed(" a ")" => realAdjointFixedSubalgebra I a
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)

namespace RealCartanRootTriple

variable {R} {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "e" => (R.expChartFixedLieEquiv (b : G))
local notation "HC" => IsHarishChandraClass (G := G) I
local notation "IsSplit(" a ")" => IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))
local notation "Z" => rankOneRootKernel α
local notation "A(" hc "," ha ")" => (P.rankOneExponentialSliceCoordinates hh hα hb hc ha)
local notation "V" => (Fin 3 → ℝ)
local notation "b₀" => ((b : R.zeroGroup) : G)
local notation "K" => LieSubalgebra.toSubmodule (Fixed(b₀))
local notation "J" => rankOneRootKernelInclusion (α := α) (b := b)

/-- The Lie algebra displacement in central and split triple coordinates. -/
def rankOneWallVector (z : rankOneRootKernel α) (x : Fin 3 → ℝ) : R.lieAlgebra :=
  (z.val : R.lieAlgebra) + (x 0 • P.positive + x 1 • R.daggerLie P.positive +
    x 2 • (P.coroot : R.lieAlgebra))

include P in
theorem finrank_rankOneRootKernel : Module.finrank ℝ Z + 1 = Module.finrank ℝ h := by
  have hs : Function.Surjective (Complex.reLm.comp α) := by
    intro t
    refine ⟨(t / 2) • P.coroot, ?_⟩
    rw [map_smul, show (Complex.reLm.comp α) P.coroot = 2 from P.coroot_value, smul_eq_mul]
    ring
  have hr := LinearMap.finrank_range_add_finrank_ker (Complex.reLm.comp α)
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self, add_comm] at hr
  exact hr

set_option maxHeartbeats 1300000 in
theorem ad_rankOneExponentialSliceCoordinates (hc : HC) (ha : IsSplit(b₀)) (z w : Z) (x y : V) :
    LieAlgebra.ad ℝ (Fixed(b₀)) (A(hc, ha) (z,x)) (A(hc, ha) (w,y)) =
      A(hc, ha) (0, (rankOneAdjointMatrix x).mulVecLin y) := by
  let v (x : V) := x 0 • P.rankOneWallPositive hh hα hb + x 1 • P.rankOneWallNegative hh hα hb +
    x 2 • P.rankOneWallCoroot (b := b)
  have hz : ⁅v x, J w⁆ = 0 := by
    rw [← lie_skew, P.rankOneRootKernelInclusion_lie_eq_zero hh hα hb, neg_zero]
  change ⁅e (J z + v x), e (J w + v y)⁆ = e (J 0 + v ((rankOneAdjointMatrix x).mulVecLin y))
  rw [← LieEquiv.map_lie, add_lie, P.rankOneRootKernelInclusion_lie_eq_zero hh hα hb,
    zero_add, lie_add, hz, zero_add, map_zero, zero_add]
  exact congrArg e (lie_eq_rankOneAdjointMatrix (P.rankOneWallIsSl2Triple hh hα hb) x y)

set_option maxHeartbeats 1500000 in
theorem fixedDiscriminant_rankOneWall (hc : HC) (ha : IsSplit(b₀)) (z : Z) (x : V)
    (hx : x 0 * x 1 + x 2 ^ 2 ≠ 0) :
    let T := LieAlgebra.ad ℝ (Fixed(b₀)) (A(hc, ha) (z,x))
    IsCompl (LinearMap.ker T) (LinearMap.range T) ∧
      Module.finrank ℝ (LinearMap.ker T) = LieAlgebra.rank ℝ R.lieAlgebra ∧
      T.charpoly.coeff (LieAlgebra.rank ℝ R.lieAlgebra) = -(4 * (x 0 * x 1 + x 2 ^ 2)) := by
  intro T
  have hT := rankOneAdjointMatrix_discriminant (A(hc, ha)).toLinearEquiv T x
    (fun w y => P.ad_rankOneExponentialSliceCoordinates hh hα hb hc ha z w x y) hx
  rw [P.finrank_rankOneRootKernel, R.finrank_cartan_eq_rank hh.1] at hT
  exact hT

open private Langlands.RealReductive.RealReductiveGroup.weylDiscriminantCoefficients_eq_coeff from
  Langlands.Representation.RealReductive.RealReductiveHarishChandraClass

variable [T2Space G]

set_option maxHeartbeats 1600000 in
/-- In any normalization, the absolute discriminant times the normalizing
determinant is the slice density times four times the absolute quadratic level. -/
theorem abs_weylDiscriminant_rankOneWall (hc : HC) (ha : IsSplit(b₀))
    (L : (Orbit(b₀) × K) ≃L[ℝ] R.lieAlgebra) (z : Z) (x : V)
    (hx : x 0 * x 1 + x 2 ^ 2 ≠ 0) :
    |(L.symm.toContinuousLinearMap.comp
      (fixedExponentialSliceBlockEquiv I b₀ ha).toContinuousLinearMap).det| *
      |R.weylDiscriminant (b₀ * R.exp (P.rankOneWallVector z x))| =
      fixedExponentialSliceDensity I b₀ L (0, A(hc, ha) (z,x)) * (4 * |x 0 * x 1 + x 2 ^ 2|) := by
  obtain ⟨hcompl, hdim, hcoeff⟩ := P.fixedDiscriminant_rankOneWall hh hα hb hc ha z x hx
  have hg : translatedCentralizerExponential I b₀ (A(hc, ha) (z,x)) =
      b₀ * R.exp (P.rankOneWallVector z x) := congrArg (b₀ * ·)
    (R.boundarylessExponential_eq_exp (P.rankOneWallVector z x))
  have hw := abs_shiftedAdjointCharpoly_coeff_translatedCentralizerExponential_normalized I
    b₀ ha L (A(hc, ha) (z,x)) hcompl
  dsimp only [fixedLieAlgebraDiscriminant] at hw
  rw [hdim, hcoeff, abs_neg, abs_mul (4 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 4), hg] at hw
  rw [R.weylDiscriminant_eq_coeff_adjointDifference_at_rank,
    ← R.weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference,
    Langlands.RealReductive.RealReductiveGroup.weylDiscriminantCoefficients_eq_coeff]
  exact hw

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
