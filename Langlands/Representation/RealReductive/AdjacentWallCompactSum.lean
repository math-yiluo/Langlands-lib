import Langlands.Representation.RealReductive.AdjacentWallReflectionSum

/-! # Compact Weyl formula on the split tube for adjacent limits -/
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

universe u v w i
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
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

open Langlands.Algebra
open scoped TensorProduct
local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "K" => R.cartanSliceSubalgebra k
local notation "ν(" a ")" => R.cartanSliceForm h (P.splitWallParameter hh a)

variable (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1))
  {Δ : Set ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)}
  {lam : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}

local notation "J" => R.compactWeylGroup k
local notation "φ" => P.inverseCayleyWeyl (And.left hh)
local notation "N" => P.inverseCayleyNormal (And.left hh)
local notation "T" => P.inverseCayleyTangent (And.left hh)

set_option maxHeartbeats 1900000 in
theorem IsWallWeylAction.coordinates {j : J} {w : W} (hw : P.IsWallWeylAction hh ht j w)
    (a : k →ₗ[ℝ] ℂ) (z : Z) (t : ℝ) :
    discreteSeriesWeylRate ht a j (T z + t • N) =
      wallOrbitWeight α ν(a) w z + t • (Complex.I * P.wallNormalExponent ν(a) w) := by
  let Λ := P.splitWallParameter hh a
  let μ := R.cartanSliceForm k (P.inverseCayleyForm hh.1 Λ)
  rw [← IsWallWeylAction.rate P hh ht hw a]
  refine (LinearMap.congr_fun (P.wallCayleyRate_chart hh Λ w) (z,t)).trans ?_
  change R.cartanSliceRestrictForm k (((φ w)⁻¹).val μ) (T z + t • N) = _
  rw [← map_inv, map_add, map_smul]
  exact congrArg₂ (· + ·) (P.inverseCayleyWeyl_tangent hh.1 Λ w⁻¹ z)
    (congrArg (t • ·) (P.inverseCayleyWeyl_normal hh.1 Λ w⁻¹))

theorem IsWallWeylAction.normal {j : J} {w : W} (hw : P.IsWallWeylAction hh ht j w)
    (a : k →ₗ[ℝ] ℂ) : (discreteSeriesWeylRate ht a j N).im = P.wallNormalRate ν(a) w := by
  have he := IsWallWeylAction.coordinates P hh ht hw a 0 1
  rw [map_zero, one_smul, zero_add, map_zero, zero_add, one_smul] at he
  rw [he, Complex.I_mul_im, wallNormalRate]

theorem IsWallWeylAction.tangent {j : J} {w : W} (hw : P.IsWallWeylAction hh ht j w)
    (a : k →ₗ[ℝ] ℂ) (z : Z) : discreteSeriesWeylRate ht a j (T z) = wallOrbitWeight α ν(a) w z := by
  simpa only [zero_smul, add_zero] using IsWallWeylAction.coordinates P hh ht hw a z 0

private theorem sum_fibers {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → κ → Prop) [∀ i j, Decidable (p i j)] (hu : ∀ i, ∃! j, p i j)
    (d f : ι → ℂ) (g : κ → ℂ) (he : ∀ i j, p i j → g j = f i) :
    (∑ j, (∑ i ∈ Finset.univ.filter (fun i => p i j), d i) * g j) = ∑ i, d i * f i := by
  simp only [Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨j,hj,huniq⟩ := hu i
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _), ite_eq_left hj, he i j hj]
  intro j' _ hn
  rw [ite_eq_right (show ¬ p i j' from fun h => hn (huniq j' h)), zero_mul]

variable [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]
  [Fintype (rootReflectionGroup (R.cartanSliceSubalgebra h))]

/-- The oriented compact Weyl numerator at a wall logarithm, with orientation
read from the transported chamber tests on the compact normal. -/
def compactWallJumpSum (A B : Set (k →ₗ[ℝ] ℂ)) (lam : k →ₗ[ℝ] ℂ) (y : k) : ℂ :=
  ∑ j : J, discreteSeriesWeylDet ht j *
    (wallJump (discreteSeriesWeylRate ht (2 • rho A) j N).im
      (discreteSeriesWeylRate ht (2 • rho B) j N).im * Complex.exp (discreteSeriesWeylRate ht lam j y))

local notation "q" => ((Module.finrank ℝ R.pSpace - Module.finrank ℝ R.lieSplitComponent) / 2)

set_option maxHeartbeats 2200000 in
theorem wallJump_sum_eq_compact (hI : R.IsInnerType) {A : Set (k →ₗ[ℝ] ℂ)}
    (hA : R.IsPositiveSystem k A) (B : Set (k →ₗ[ℝ] ℂ)) (lam : k →ₗ[ℝ] ℂ) (x : k) (z : Z) :
    (∑ w : W, wallJump (P.wallNormalRate ν(2 • rho A) w) (P.wallNormalRate ν(2 • rho B) w) *
      P.symmetricWallPhase hh ht lam x w * Complex.exp (wallOrbitWeight α ν(lam) w z)) =
      (-1 : ℂ) ^ (q) * P.compactWallJumpSum hh ht A B lam (x + T z) := by
  let g (w : W) := wallJump (P.wallNormalRate ν(2 • rho A) w) (P.wallNormalRate ν(2 • rho B) w) *
    Complex.exp (P.wallCayleyRate hh ν(lam) w x + wallOrbitWeight α ν(lam) w z)
  trans (-1 : ℂ) ^ (q) * ∑ w : W, P.wallActionSign hh ht w * g w
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    unfold symmetricWallPhase g
    rw [Complex.exp_add]
    ring
  congr 1
  have hreg := P.splitWallParameter_regular_two_rho hh ht hA
  refine sum_fibers (P.IsWallWeylAction hh ht)
    (P.existsUnique_wallWeylAction hh ht hA hI hreg) (discreteSeriesWeylDet ht)
    (fun j => wallJump (discreteSeriesWeylRate ht (2 • rho A) j N).im
      (discreteSeriesWeylRate ht (2 • rho B) j N).im *
        Complex.exp (discreteSeriesWeylRate ht lam j (x + T z))) g ?_
  intro j w hw
  unfold g
  rw [IsWallWeylAction.normal P hh ht hw, IsWallWeylAction.normal P hh ht hw,
    IsWallWeylAction.rate P hh ht hw lam, map_add, IsWallWeylAction.tangent P hh ht hw]

variable {X : (R.cartanSliceSubalgebra h)} (B : SortedWeightBasis (R.cartanSliceSubalgebra h) X)
  (C : WeightBasis (R.cartanSliceSubalgebra h))
  {S : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)} {β : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}

local notation "Δ₁" => ((insert β S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "Δ₂" => ((insert (-β) S : Finset _) : Set (k →ₗ[ℝ] ℂ))
variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup]
  [BorelSpace R.zeroGroup] {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
  {χ₁ χ₂ : R.splitComponent →* ℂˣ} {δ₁ δ₂ : HilbertRepresentation.{v,w} G}
  {Θ₁ Θ₂ : G → ℂ}

include hα hb in
set_option maxHeartbeats 2600000 in
/-- Compact Weyl formula for the sum of two adjacent limit traces on the split tube. -/
theorem adjacentLimitWall_compact [ConnectedSpace G] [T2Space G] [SecondCountableTopology G]
    (hR : R.IsConnectedRealPoints) (hβ : β ∉ S) (hn : -β ∉ S)
    (h₁ : R.IsLimitOfDiscreteSeries k lam Δ₁ δ₁) (h₂ : R.IsLimitOfDiscreteSeries k lam Δ₂ δ₂)
    (hΘ₁ : IsLocalRegularTraceDensity δ₁ χ₁ μ Θ₁) (hΘ₂ : IsLocalRegularTraceDensity δ₂ χ₂ μ Θ₂)
    (hX : IsRealRegular H X) (x : k) (hx : R.exp (x : R.lieAlgebra) = (b : G)) :
    ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      P.splitWallDenominator B b (C.rho X) (z,t) *
          (Θ₁ (rankOneRayPoint b P.coroot (z,t)) + Θ₂ (rankOneRayPoint b P.coroot (z,t))) =
        2 * (Complex.I * rankOneWallDerivative (P.splitWallDenominator B b (C.rho X)) 0 /
          P.symmetricWallDerivative hh (insert β S) x) *
          ((-1 : ℂ) ^ (q) * P.compactWallJumpSum hh h₁.1 Δ₁ Δ₂ lam (x + T z)) := by
  have he := P.adjacentLimitWall hh hα hb B C hR hβ hn h₁ h₂ hΘ₁ hΘ₂ hX x hx
  filter_upwards [he] with z hz
  intro t ht
  rw [hz t ht, P.adjacentWallCoefficient_sum hh hα h₁.1 B C hβ hn h₁.2.2.1 h₂.2.2.1,
    P.wallJump_sum_eq_compact hh h₁.1 R.isInnerType_of_connectedSpace h₁.2.2.1]

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
