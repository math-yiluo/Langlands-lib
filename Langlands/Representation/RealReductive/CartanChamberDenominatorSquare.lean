import Langlands.Representation.RealReductive.CartanChamberWallZero
import Langlands.Representation.RealReductive.CartanSliceDenominatorSquare
import Langlands.Representation.RealReductive.RealCartanWallCharts

/-! # The two chamber denominators as rank-one ray denominators -/

set_option autoImplicit false
noncomputable section

open Langlands.Algebra.HarishChandra Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical ContDiff Manifold

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {α : h →ₗ[ℝ] ℂ}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

section

variable {X : R.cartanSliceSubalgebra h} (B : SortedWeightBasis (R.cartanSliceSubalgebra h) X)
  (C : WeightBasis (R.cartanSliceSubalgebra h)) (b : R.cartanSubgroup h)

local notation "e" => LieEquiv.toLinearEquiv (R.cartanSliceEquiv h)

theorem cartanChamberDenominator_eq_slice (hh : R.IsThetaStableCartan h) (x : h) :
    cartanChamberDenominator B (C.rho X) e (R.cartanSliceAdjointEigenvalue B (b : G)) x =
      R.cartanSliceDenominator B C b x := by
  unfold cartanSliceDenominator
  simp_rw [R.cartanSliceAdjointEigenvalue_mul_cartanSlice B hh.1
    (R.mem_cartanSubgroup.mp b.property)]
  rfl

/-- The constant relating the squared chamber denominator to the Weyl
  discriminant does not depend on the displacement from the base. -/
theorem cartanChamberDenominator_sq (h₀ : R.zeroGroup = ⊤) (hh : R.IsThetaStableCartan h) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x : h,
      cartanChamberDenominator B (C.rho X) e (R.cartanSliceAdjointEigenvalue B (b : G)) x ^ 2 =
        c * R.weylDiscriminant ((b : G) * R.cartanSlice h x) := by
  refine ⟨∏ i : B.NegativeLetterIndex, -(R.cartanRootCharacter h (R.cartanSliceWeight B i) b : ℂ),
    Finset.prod_ne_zero_iff.mpr (fun _ _ => neg_ne_zero.mpr (Units.ne_zero _)), fun x => ?_⟩
  rw [cartanChamberDenominator_eq_slice B C b hh]
  exact R.cartanSliceDenominator_sq B C b h₀ hh x

end

namespace RealCartanRootTriple

variable (P : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)
  (hα : R.IsRealCartanRoot h α) {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "Z" => rankOneRootKernel α

include hh in
theorem isRankOneRayDenominator_split (h₀ : R.zeroGroup = ⊤)
    {X : R.cartanSliceSubalgebra h} (B : SortedWeightBasis (R.cartanSliceSubalgebra h) X)
    (C : WeightBasis (R.cartanSliceSubalgebra h)) (b : R.cartanSubgroup h) :
    IsRankOneRayDenominator b P.coroot (P.splitWallDenominator B b (C.rho X)) := by
  obtain ⟨c,hc,he⟩ := cartanChamberDenominator_sq B C b h₀ hh
  exact ⟨(contDiff_cartanChamberDenominator B (C.rho X) (R.cartanSliceEquiv h).toLinearEquiv
    (R.cartanSliceAdjointEigenvalue B (b : G))).comp
    P.splitWallChart.toContinuousLinearEquiv.contDiff, c, hc, fun p => he (P.splitWallChart p)⟩

local notation "K" => P.inverseCayleyCartan (And.left hh)

/-- The denominator of the transformed chamber along the compact ray. -/
def compactWallDenominator {X : R.cartanSliceSubalgebra K}
    (B : SortedWeightBasis (R.cartanSliceSubalgebra K) X)
    (b : R.cartanSubgroup h) (ρ : R.cartanSliceSubalgebra K →ₗ[ℂ] ℂ) (p : Z × ℝ) : ℂ :=
  cartanChamberDenominator B ρ (R.cartanSliceEquiv K).toLinearEquiv
    (R.cartanSliceAdjointEigenvalue B (b : G)) (P.compactWallChart hh p)

include hα hb in
set_option maxHeartbeats 800000 in
theorem isRankOneRayDenominator_compact (h₀ : R.zeroGroup = ⊤)
    {X : R.cartanSliceSubalgebra K} (B : SortedWeightBasis (R.cartanSliceSubalgebra K) X)
    (C : WeightBasis (R.cartanSliceSubalgebra K)) :
    IsRankOneRayDenominator b P.compactDirection (P.compactWallDenominator hh B b (C.rho X)) := by
  obtain ⟨c,hc,he⟩ := cartanChamberDenominator_sq B C (P.compactWallPoint hh hα hb) h₀
    (P.isThetaStableCartan_inverseCayleyCartan hh)
  exact ⟨(contDiff_cartanChamberDenominator B (C.rho X) (R.cartanSliceEquiv K).toLinearEquiv
    (R.cartanSliceAdjointEigenvalue B (b : G))).comp
    (P.compactWallChart hh).toContinuousLinearEquiv.contDiff, c, hc,
    fun p => he (P.compactWallChart hh p)⟩

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
