import Langlands.Representation.RealReductive.DiscreteSeriesRayGrowth
import Langlands.Representation.RealReductive.CartanChamberRay
import Langlands.Representation.RealReductive.FixedRealCartanChamber

/-! # Growth in chambers of fixed real roots -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Langlands.Algebra.HarishChandra Langlands.Algebra LieModule
open scoped Classical ContDiff Manifold Topology

namespace Langlands.RealReductive.RealReductiveGroup

universe u v i

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "W" => rootReflectionGroup H
local notation "L" => R.splitCartanInclusion 𝔱

variable [Fintype (rootReflectionGroup (R.cartanSliceSubalgebra 𝔱))]
  {ν : R.cartanSliceSubalgebra 𝔱 →ₗ[ℂ] ℂ} {c : rootReflectionGroup (R.cartanSliceSubalgebra 𝔱) → ℂ}

/-- Coefficients in coordinates based at the compact factor. -/
def cartanChamberCoefficient (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
    (ν : R.cartanSliceSubalgebra 𝔱 →ₗ[ℂ] ℂ)
    (c : rootReflectionGroup (R.cartanSliceSubalgebra 𝔱) → ℂ) (d : 𝔱) (a : ℂ)
    (w : rootReflectionGroup (R.cartanSliceSubalgebra 𝔱)) : ℂ :=
  a * c w / Complex.exp (R.cartanSliceRestrictForm 𝔱 (w.val ν) d)

set_option maxHeartbeats 1000000 in
theorem HasChamberRayGrowth.translate {ι : Type i} {α : ι → 𝔱 →ₗ[ℝ] ℂ}
    (h : R.HasChamberRayGrowth α ν c) (d : 𝔱) (a : ℂ) :
    R.HasChamberRayGrowth α ν (R.cartanChamberCoefficient ν c d a) := by
  intro Y hY
  obtain ⟨U, ho, hn, hb⟩ := h Y hY
  refine ⟨(fun x : 𝔱 => x - d) ⁻¹' U, ho.preimage (continuous_id.sub continuous_const), ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hn
    exact ⟨x + d, show x + d - d ∈ U by rwa [add_sub_cancel_right]⟩
  intro x hx
  obtain ⟨M, n, hm⟩ := hb (x - d) hx
  refine ⟨‖a‖ * M, n, ?_⟩
  filter_upwards [hm] with t ht
  rw [mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht (norm_nonneg a))
  rw [← norm_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [cartanChamberCoefficient, show x + t • L Y = d + (x - d + t • L Y) by rw [← add_assoc, add_sub_cancel],
    map_add, Complex.exp_add, ← mul_assoc, div_mul_cancel₀ _ (Complex.exp_ne_zero _), mul_assoc]

variable {k : R.cartanSubgroup 𝔱} {d : ↥(𝔱.toSubmodule ⊓ R.pSpace)} {s : Finset (𝔱 →ₗ[ℝ] ℂ)}
  {X₀ : (R.cartanSliceSubalgebra 𝔱)} (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X₀) (C : WeightBasis (R.cartanSliceSubalgebra 𝔱))
local notation "k₀" => ((k : R.zeroGroup) : G)

set_option maxHeartbeats 1200000 in
/-- The oriented fixed real roots determine the directions in which an
open family of regular rays carries the initial numerator germ. -/
theorem IsFixedWallBasis.hasChamberRayGrowth (hb : R.IsFixedWallBasis k d s)
    (h₀ : R.zeroGroup = ⊤) (ht : R.IsThetaStableCartan 𝔱)
    (hk : k₀ ∈ R.maximalCompact) (hg : R.IsRegular (k₀ * R.exp d.val))
    {θ : G → ℂ} (hθ : R.HasPolynomialWeylBound θ)
    (hloc : ∀ z : 𝔱, R.IsRegular (k₀ * R.cartanSlice 𝔱 z) →
      ∃ b, R.HasCartanSliceNumerator B (C.rho X₀) (k₀ * R.cartanSlice 𝔱 z) θ
        (fun w : W => w.val ν) b)
    (hexp : R.HasCartanSliceNumerator B (C.rho X₀) (k₀ * R.exp d.val) θ
      (fun w : W => w.val ν) c) :
    R.HasChamberRayGrowth (fun i : s => i.val) ν c := by
  intro Y hY
  refine R.exists_polynomialBound_cartanExpansion B C ⟨k, k.property, hk⟩
    (fun w : W => w.val ν) h₀ ht hθ hloc (L d) (L Y) Y.property.2 hexp ?_
  intro V hV
  refine exists_regular_chamberRay h₀ ht hk hg (Y := Y) ?_ hV
  intro β hβ hp
  exact hb.defines Y (fun γ hγ => hY ⟨γ, hγ⟩) β ⟨hβ, hp⟩

end Langlands.RealReductive.RealReductiveGroup
