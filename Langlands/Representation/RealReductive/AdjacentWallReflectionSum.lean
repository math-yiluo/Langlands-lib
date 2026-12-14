import Langlands.Representation.RealReductive.AdjacentLimitWall

/-! # The single-phase Weyl sum for adjacent limits -/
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

/-- The oriented change in the negative half-line indicator. -/
def wallJump (a b : ℝ) : ℂ :=
  (if a < 0 then 1 else 0) - (if b < 0 then 1 else 0)

private theorem wallJump_neg {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    wallJump (-a) (-b) = - wallJump a b := by
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb <;>
    simp [wallJump, ha, hb, ha.asymm, hb.asymm]

private theorem jump_coeff (a b : ℝ) (u v c d : ℂ) :
    (if a < 0 then u / v * (c - d) else 0) + (if b < 0 then u / -v * (c - d) else 0) =
      u / v * (wallJump a b * (c - d)) := by
  unfold wallJump
  split <;> split <;> simp [div_neg]
  ring

private theorem sum_reflection {ι : Type*} [Fintype ι] (p : Equiv.Perm ι) (D : ℂ)
    (c f g r : ι → ℂ) (hc : ∀ i, c i = D * (r i * (f i - f (p i))))
    (hr : ∀ i, r (p i) = -r i) (hg : ∀ i, g (p i) = g i) :
    (∑ i, c i * g i) = 2 * D * ∑ i, r i * f i * g i := by
  have he : (∑ i, r i * f (p i) * g i) = -∑ i, r i * f i * g i := by
    rw [← Equiv.sum_comp p (fun i => r i * f i * g i), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hr, hg, neg_mul, neg_mul, neg_neg]
  calc
    _ = D * ((∑ i, r i * f i * g i) - ∑ i, r i * f (p i) * g i) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hc]
      ring
    _ = _ := by rw [he]; ring

include ht in
set_option maxHeartbeats 1300000 in
theorem splitWallParameter_regular_two_rho (hΔ : R.IsPositiveSystem k Δ) :
    IsRealCorootRegular ν(2 • rho Δ) := by
  have hzero : R.IsDominant k Δ 0 := fun _ _ => by simp [rootPairing]
  have hr := (R.regular_shift_of_isDominant ht hΔ hzero (R.isStrictlyDominant_two_rho ht hΔ)).1
  rw [zero_add] at hr
  apply (P.splitWallParameter_coroots hh ht).regular ht hr
  intro x
  rw [two_nsmul, LinearMap.add_apply, Complex.add_re, R.rho_re_eq_zero ht hΔ, add_zero]

include ht hα in
theorem wallNormalRate_two_rho_ne_zero (hΔ : R.IsPositiveSystem k Δ) (w : W) :
    P.wallNormalRate ν(2 • rho Δ) w ≠ 0 := by
  have hr := P.splitWallParameter_regular_two_rho hh ht hΔ
  obtain ⟨r,hr,he⟩ := hr.weyl (R.isSplitCartan_cartanSliceSubalgebra h hh.1) w⁻¹
    _ _ (P.normalized_sliceCoroot hα)
  change P.wallNormalExponent ν(2 • rho Δ) w = (r : ℂ) at he
  rwa [wallNormalRate, he, Complex.ofReal_re]

open private wallReflectionRoot_kernel from Langlands.Representation.RealReductive.RealCartanWallOrbit

set_option maxHeartbeats 1100000 in
theorem wallOrbitWeight_partner (a : H →ₗ[ℂ] ℂ) (w : W) (z : Z) :
    wallOrbitWeight α a (P.wallPartner hα w) z = wallOrbitWeight α a w z := by
  let i := P.wallReflectionRoot hα
  let y := R.cartanSliceEquiv h ((1 : ℂ) ⊗ₜ[ℝ] z.val)
  change (w * i.reflection).val.symm a y = w.val.symm a y
  rw [i.inverse_orbit_mul_reflection, i.reflection_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, show i.root y = 0 from wallReflectionRoot_kernel P hα z,
    smul_zero, sub_zero]

variable [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]
  {X : (R.cartanSliceSubalgebra h)} (B : SortedWeightBasis (R.cartanSliceSubalgebra h) X)
  (C : WeightBasis (R.cartanSliceSubalgebra h))
  {S : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)} {β : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}

local notation "Δ₁" => ((insert β S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "Δ₂" => ((insert (-β) S : Finset _) : Set (k →ₗ[ℝ] ℂ))

variable [Fintype (rootReflectionGroup (R.cartanSliceSubalgebra h))]

set_option maxHeartbeats 2100000 in
/-- Reindex the reflected terms. Each unreflected term occurs twice, with
orientation given by the change of chamber. -/
theorem adjacentWallCoefficient_sum (hβ : β ∉ S) (hn : -β ∉ S)
    (h₁ : R.IsPositiveSystem k Δ₁) (h₂ : R.IsPositiveSystem k Δ₂)
    (lam : k →ₗ[ℝ] ℂ) (x : k) (z : Z) :
    (∑ w : W, P.adjacentWallCoefficient hh hα ht B C b lam S β x w *
      Complex.exp (wallOrbitWeight α ν(lam) w z)) =
    2 * (Complex.I * rankOneWallDerivative (P.splitWallDenominator B b (C.rho X)) 0 /
      P.symmetricWallDerivative hh (insert β S) x) *
      ∑ w : W, wallJump (P.wallNormalRate ν(2 • rho Δ₁) w) (P.wallNormalRate ν(2 • rho Δ₂) w) *
        P.symmetricWallPhase hh ht lam x w * Complex.exp (wallOrbitWeight α ν(lam) w z) := by
  refine sum_reflection (P.wallPartner hα) _ _ (P.symmetricWallPhase hh ht lam x)
    (fun w => Complex.exp (wallOrbitWeight α ν(lam) w z))
    (fun w => wallJump (P.wallNormalRate ν(2 • rho Δ₁) w) (P.wallNormalRate ν(2 • rho Δ₂) w)) ?_ ?_ ?_
  · intro w
    unfold adjacentWallCoefficient symmetricSplitWallCoefficient
    rw [P.symmetricWallDerivative_flip hh S β hβ hn x]
    exact jump_coeff _ _ _ _ _ _
  · intro w
    rw [P.wallNormalRate_partner hα, P.wallNormalRate_partner hα]
    exact wallJump_neg (P.wallNormalRate_two_rho_ne_zero hh hα ht h₁ w)
      (P.wallNormalRate_two_rho_ne_zero hh hα ht h₂ w)
  · intro w
    exact congrArg Complex.exp (P.wallOrbitWeight_partner hα _ w z)

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
