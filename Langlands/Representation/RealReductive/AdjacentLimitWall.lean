import Langlands.Representation.RealReductive.SymmetricLimitWall

/-! # Cancellation of nonconstant normal modes for adjacent limits -/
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

open private rootPairing_self_pos from Langlands.Representation.RealReductive.CompactCartanRhoDominance

include ht hα in
set_option maxHeartbeats 1600000 in
/-- On every mode with nonzero normal exponent the chamber selector agrees
with the sign of the parameter itself, even for singular parameters. -/
theorem wallNormalRate_neg_iff_of_dominant (hΔ : R.IsPositiveSystem k Δ)
    (hd : R.IsDominant k Δ lam) (hi : ∀ X, (lam X).re = 0)
    (w : W) (hw : P.wallNormalExponent ν(lam) w ≠ 0) :
    P.wallNormalRate ν(2 • rho Δ) w < 0 ↔ P.wallNormalRate ν(lam) w < 0 := by
  have hw' := (P.splitWallParameter_coroots hh ht).weyl
    (R.isSplitCartan_cartanSliceSubalgebra h hh.1) w⁻¹
  obtain ⟨γ,hγ,he⟩ := hw' _ _ (P.normalized_sliceCoroot hα)
  have he' (a : k →ₗ[ℝ] ℂ) (ha : ∀ X, (a X).re = 0) :
      P.wallNormalExponent ν(a) w = (R.compactCartanCorootEvaluation γ a : ℂ) :=
    (he a).trans (R.compactCartanForm_corootElement ht hγ ha)
  have hp := div_pos (show (0 : ℝ) < 2 by norm_num) (rootPairing_self_pos R ht hγ)
  have hr (X : k) : ((2 • rho Δ) X).re = 0 := by
    rw [two_nsmul, LinearMap.add_apply, Complex.add_re, R.rho_re_eq_zero ht hΔ, add_zero]
  have hn : R.rootPairing k lam γ ≠ 0 := by
    intro h0
    apply hw
    rw [he' lam hi, R.compactCartanCorootEvaluation_apply, h0, mul_zero, Complex.ofReal_zero]
  have hmul {a b : ℝ} (ha : 0 < a) : a * b < 0 ↔ b < 0 := by
    exact ⟨fun hm => lt_of_not_ge fun h => (mul_nonneg ha.le h).not_gt hm,
      fun hm => mul_neg_of_pos_of_neg ha hm⟩
  unfold wallNormalRate
  rw [he' _ hr, he' lam hi, Complex.ofReal_re, Complex.ofReal_re,
    R.compactCartanCorootEvaluation_apply, R.compactCartanCorootEvaluation_apply,
    hmul hp, hmul hp]
  have hρ := R.isStrictlyDominant_two_rho ht hΔ
  rcases R.mem_or_neg_mem_of_isPositiveSystem ht hΔ hγ with h | h
  · exact iff_of_false (hρ _ h).not_gt (hd _ h).not_gt
  · have hneg (a : k →ₗ[ℝ] ℂ) : R.rootPairing k a (-γ) = -R.rootPairing k a γ := by
      simp only [R.rootPairing_eq_im_apply_corootVector k ht.1, LinearMap.neg_apply, Complex.neg_im]
    have h₁ := hρ _ h
    have h₂ := hd _ h
    rw [hneg, neg_pos] at h₁
    rw [hneg, neg_nonneg] at h₂
    exact iff_of_true h₁ (lt_of_le_of_ne h₂ hn)

variable [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]
  {X : (R.cartanSliceSubalgebra h)} (B : SortedWeightBasis (R.cartanSliceSubalgebra h) X)
  (C : WeightBasis (R.cartanSliceSubalgebra h))
  {S : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)} {β : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}

local notation "Δ₁" => ((insert β S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "Δ₂" => ((insert (-β) S : Finset _) : Set (k →ₗ[ℝ] ℂ))

/-- Sum of the two adjacent chamber coefficients in a common normalization. -/
def adjacentWallCoefficient (b : R.cartanSubgroup h) (lam : k →ₗ[ℝ] ℂ)
    (S : Finset (k →ₗ[ℝ] ℂ)) (β : k →ₗ[ℝ] ℂ) (x : k) (w : W) : ℂ :=
  P.symmetricSplitWallCoefficient hh hα ht B C b lam (insert β S) x w +
  P.symmetricSplitWallCoefficient hh hα ht B C b lam (insert (-β) S) x w

set_option maxHeartbeats 1800000 in
theorem adjacentWallCoefficient_eq_zero (hβ : β ∉ S) (hn : -β ∉ S)
    (h₁ : R.IsPositiveSystem k Δ₁) (h₂ : R.IsPositiveSystem k Δ₂)
    (hd₁ : R.IsDominant k Δ₁ lam) (hd₂ : R.IsDominant k Δ₂ lam)
    (hi : ∀ X, (lam X).re = 0) (x : k) (w : W) (hw : P.wallNormalExponent ν(lam) w ≠ 0) :
    P.adjacentWallCoefficient hh hα ht B C b lam S β x w = 0 := by
  unfold adjacentWallCoefficient symmetricSplitWallCoefficient
  simp only [P.wallNormalRate_neg_iff_of_dominant hh hα ht h₁ hd₁ hi w hw,
    P.wallNormalRate_neg_iff_of_dominant hh hα ht h₂ hd₂ hi w hw,
    P.symmetricWallDerivative_flip hh S β hβ hn x, div_neg, neg_mul]
  split <;> simp only [add_neg_cancel, add_zero]

variable [Fintype (rootReflectionGroup (R.cartanSliceSubalgebra h))]
  {Θ₁ Θ₂ : G → ℂ}

omit [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))] in
include hh in
set_option maxHeartbeats 2200000 in
private theorem sum_on_wall_kernel (a : H →ₗ[ℂ] ℂ) (z : Z) (t : ℝ)
    {c d : W → ℂ}
    (hc : R.HasBasedCartanExpansion B C b Θ₁ (fun w : W => w.val.symm a)
      (P.splitWallChart (z,t)) c)
    (hd : R.HasBasedCartanExpansion B C b Θ₂ (fun w : W => w.val.symm a)
      (P.splitWallChart (z,t)) d)
    (hs : ∀ w, P.wallNormalExponent a w ≠ 0 → c w + d w = 0) :
    P.splitWallDenominator B b (C.rho X) (z,t) *
        (Θ₁ (rankOneRayPoint b P.coroot (z,t)) + Θ₂ (rankOneRayPoint b P.coroot (z,t))) =
      ∑ w : W, (c w + d w) * Complex.exp (wallOrbitWeight α a w z) := by
  rw [mul_add, splitWallDenominator, R.cartanChamberDenominator_eq_slice B C b hh]
  unfold HasBasedCartanExpansion at hc hd
  refine (congrArg₂ (· + ·) hc.eq_of_nhds hd.eq_of_nhds).trans ?_
  unfold schmidCartanWallExpansion
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rw [← add_mul]
  by_cases hw : P.wallNormalExponent a w = 0
  · have h0 : R.cartanSliceRestrictForm h (w.val.symm a) P.coroot = 0 := hw
    rw [splitWallChart_apply, map_add, map_smul, h0, smul_zero, add_zero]
    rfl
  · exact (mul_eq_zero_of_left (hs w hw) _).trans (mul_eq_zero_of_left (hs w hw) _).symm

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup]
  [BorelSpace R.zeroGroup] {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
  {χ₁ χ₂ : R.splitComponent →* ℂˣ} {δ₁ δ₂ : HilbertRepresentation.{v,w} G}

include hb in
set_option maxHeartbeats 2600000 in
/-- The split numerator of the sum of adjacent limits is constant in the
positive normal coordinate. The expansion on the right is purely tangential. -/
theorem adjacentLimitWall [ConnectedSpace G] [T2Space G] [SecondCountableTopology G]
    (hR : R.IsConnectedRealPoints) (hβ : β ∉ S) (hn : -β ∉ S)
    (h₁ : R.IsLimitOfDiscreteSeries k lam Δ₁ δ₁) (h₂ : R.IsLimitOfDiscreteSeries k lam Δ₂ δ₂)
    (hΘ₁ : IsLocalRegularTraceDensity δ₁ χ₁ μ Θ₁) (hΘ₂ : IsLocalRegularTraceDensity δ₂ χ₂ μ Θ₂)
    (hX : IsRealRegular H X) (x : k) (hx : R.exp (x : R.lieAlgebra) = (b : G)) :
    ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      P.splitWallDenominator B b (C.rho X) (z,t) *
          (Θ₁ (rankOneRayPoint b P.coroot (z,t)) + Θ₂ (rankOneRayPoint b P.coroot (z,t))) =
        ∑ w : W, P.adjacentWallCoefficient hh hα h₁.1 B C b lam S β x w *
          Complex.exp (wallOrbitWeight α ν(lam) w z) := by
  have he₁ := P.symmetricLimitWall (S := insert β S) hh hα hb B C hR h₁ hΘ₁ hX x hx
  have he₂ := P.symmetricLimitWall (S := insert (-β) S) hh hα hb B C hR h₂ hΘ₂ hX x hx
  filter_upwards [he₁,he₂] with z hz₁ hz₂
  intro t ht
  refine P.sum_on_wall_kernel hh B C ν(lam) z t (hz₁ t ht) (hz₂ t ht) ?_
  exact P.adjacentWallCoefficient_eq_zero (b := b) hh hα h₁.1 B C hβ hn h₁.2.2.1 h₂.2.2.1
    h₁.2.2.2.1 h₂.2.2.2.1 (IsHarishChandraParameter.re_eq_zero R h₁.1 h₁.2.1) x

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
