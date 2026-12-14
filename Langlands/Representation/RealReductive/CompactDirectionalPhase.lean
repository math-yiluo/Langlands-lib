import Langlands.Representation.RealReductive.AdjacentWallDiscriminant
import Langlands.Representation.RealReductive.CompactWallOrientation
import Langlands.Representation.RealReductive.CompactCartanDominantParameter
import Langlands.Representation.RealReductive.EllipticCartanWeylSignProof
import Langlands.Representation.RealReductive.EllipticCartanWeylAverage

/-! # Transport of the compact denominator phase along a Weyl orbit -/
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

variable {t : LieSubalgebra ℝ R.lieAlgebra}

open private neg_image_sdiff_positives from
  Langlands.Representation.RealReductive.EllipticCartanWeylAverage

local notation "V" => (t →ₗ[ℝ] ℂ)
variable {S U : Finset (t →ₗ[ℝ] ℂ)}

private theorem symmetric_change (hs : R.IsCartanPositiveSystem t S)
    (hu : R.IsCartanPositiveSystem t U) (x : t) :
    schmidSymmetricDenominator U (fun γ => γ x) =
      (-1 : ℂ) ^ (U \ S).card * schmidSymmetricDenominator S (fun γ => γ x) := by
  let f (γ : V) := Complex.exp (γ x / 2) - Complex.exp (-(γ x / 2))
  have he (γ : V) : f γ = -f (-γ) := by simp [f, neg_div]
  have hdiff : ∏ γ ∈ U \ S, f γ = (-1 : ℂ) ^ (U \ S).card * ∏ γ ∈ S \ U, f γ := by
    calc
      _ = ∏ γ ∈ U \ S, -f (-γ) := Finset.prod_congr rfl fun γ _ => he γ
      _ = _ := by
        rw [Finset.prod_neg, ← Finset.prod_image (f := f) (fun _ _ _ _ e => neg_injective e),
          neg_image_sdiff_positives hs hu]
  change ∏ γ ∈ U, f γ = (-1 : ℂ) ^ (U \ S).card * ∏ γ ∈ S, f γ
  rw [← Finset.prod_sdiff (show S ∩ U ⊆ U from Finset.inter_subset_right),
    show U \ (S ∩ U) = U \ S by ext; simp, hdiff, mul_assoc,
    ← show S \ (S ∩ U) = S \ U by ext; simp,
    Finset.prod_sdiff (show S ∩ U ⊆ S from Finset.inter_subset_left)]

variable [ConnectedSpace G] (ht : R.IsCompactCartan t)
local notation "J" => R.compactWeylGroup t

set_option maxHeartbeats 1300000 in
theorem symmetricDenominator_weyl (hs : R.IsPositiveSystem t (S : Set V)) (j : J) :
    ‖discreteSeriesWeylDet ht j‖ = 1 ∧ discreteSeriesWeylDet ht j * discreteSeriesWeylDet ht j = 1 ∧
    ∀ x : t, schmidSymmetricDenominator S (fun γ => γ (discreteSeriesWeylInverse ht j x)) =
      discreteSeriesWeylDet ht j * schmidSymmetricDenominator S (fun γ => γ x) := by
  have hS : R.IsCartanPositiveSystem t S := by
    obtain ⟨X,hX,e⟩ := hs
    rw [show S = R.compactCartanPositiveFinset ht X from Finset.coe_injective
      (e.trans (R.coe_compactCartanPositiveFinset ht X).symm)]
    exact R.isCartanPositiveSystem_compactCartanPositiveFinset ht hX
  let n := j.out
  let hg := R.conjSubalgebra_eq_of_compactCartanWeylNormalizer ht n
  let T := R.cartanRootTransport hg
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan ht
  have hc : ConnectedSpace R.zeroGroup := (R.fullSliceEquiv h₀).toHomeomorph.connectedSpace_iff.mpr inferInstance
  have hd : discreteSeriesWeylDet ht j = (-1 : ℂ) ^ (S.image T \ S).card :=
    R.det_adjoint_restrict_eq_neg_one_pow hc ht.isThetaStableCartan hS ((R.fullSliceEquiv h₀).symm n)
      ((compactCartanCharacterData R t ht).2.1 (n : G) n.property)
  rw [hd]
  refine ⟨by simp, by rw [← mul_pow]; simp, fun x => ?_⟩
  rw [← symmetric_change hS (R.isCartanPositiveSystem_image_transport hg hS)]
  unfold schmidSymmetricDenominator
  rw [Finset.prod_image (cartanRootTransport_injective hg).injOn]
  have he : discreteSeriesWeylInverse ht j x = cartanAdjointInv hg x := by
    apply Subtype.ext
    exact R.coe_cartanConjLieEquiv_symm hg x
  rw [he]
  rfl

/-- Phase including the factor from rotating the normal direction, evaluated
along a specified vector in the compact Cartan. -/
def compactDirectionalPhase (S : Finset V) (x Y : t) : ℂ :=
  let d := deriv (fun s : ℝ => schmidSymmetricDenominator S (fun γ => γ (x + s • Y))) 0
  Complex.I * ‖d‖ / d

omit [ConnectedSpace G] in
theorem compactDirectionalPhase_neg (S : Finset V) (x Y : t) :
    compactDirectionalPhase S x (-Y) = -compactDirectionalPhase S x Y := by
  let f := fun s : ℝ => schmidSymmetricDenominator S (fun γ => γ (x + s • Y))
  have e : (fun s : ℝ => schmidSymmetricDenominator S (fun γ => γ (x + s • -Y))) =
      fun s => f (-s) := by simp [f]
  unfold compactDirectionalPhase
  rw [e, deriv_comp_neg, neg_zero]
  simp [f, div_neg]

set_option maxHeartbeats 1200000 in
theorem compactDirectionalPhase_weyl (hs : R.IsPositiveSystem t (S : Set V)) (j : J) (x Y : t) :
    compactDirectionalPhase S (discreteSeriesWeylInverse ht j x) (discreteSeriesWeylInverse ht j Y) =
      discreteSeriesWeylDet ht j * compactDirectionalPhase S x Y := by
  obtain ⟨hn,hd,he⟩ := symmetricDenominator_weyl ht hs j
  have e : (fun s : ℝ => schmidSymmetricDenominator S (fun γ => γ
      (discreteSeriesWeylInverse ht j x + s • discreteSeriesWeylInverse ht j Y))) =
      fun s : ℝ => discreteSeriesWeylDet ht j * schmidSymmetricDenominator S (fun γ => γ (x + s • Y)) := by
    funext s
    simpa only [map_add, map_smul] using he (x + s • Y)
  unfold compactDirectionalPhase
  rw [e, deriv_const_mul_field]
  dsimp only
  rw [norm_mul, hn, one_mul, div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv,
    inv_eq_of_mul_eq_one_right hd]
  ring

namespace RealCartanRootTriple

omit [ConnectedSpace G] in
private theorem oriented_phase (S : Finset V) (β : V) (x Y : t) :
    compactDirectionalPhase S x Y * corootOrientation β Y =
      if Y = R.compactCartanCorootGenerator β ∨ Y = -R.compactCartanCorootGenerator β then
        -compactDirectionalPhase S x (R.compactCartanCorootGenerator β) else 0 := by
  unfold corootOrientation
  by_cases hp : Y = R.compactCartanCorootGenerator β
  · by_cases hn : Y = -R.compactCartanCorootGenerator β
    · have h := compactDirectionalPhase_neg S x (R.compactCartanCorootGenerator β)
      rw [← hn, hp] at h
      have hz : compactDirectionalPhase S x (R.compactCartanCorootGenerator β) = 0 := by
        apply (mul_eq_zero.mp (show (2 : ℂ) * compactDirectionalPhase S x (R.compactCartanCorootGenerator β) = 0 by
          rw [two_mul, ← sub_neg_eq_add, ← h, sub_self])).resolve_left
        norm_num
      rw [ite_eq_left hp, ite_eq_left hn, ite_eq_left (Or.inl hp), hz, sub_self, mul_zero, neg_zero]
    · rw [ite_eq_left hp, ite_eq_right hn, ite_eq_left (Or.inl hp), hp, zero_sub, mul_neg_one]
  by_cases hn : Y = -R.compactCartanCorootGenerator β
  · rw [ite_eq_right hp, ite_eq_left hn, ite_eq_left (Or.inr hn), hn, sub_zero, mul_one, compactDirectionalPhase_neg]
  rw [ite_eq_right hp, ite_eq_right hn, ite_eq_right (not_or.mpr ⟨hp, hn⟩), sub_self, mul_zero]

variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)

local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "N" => P.inverseCayleyNormal (And.left hh)

omit [ConnectedSpace G] in
theorem compactWallPhase_eq_directional (A : Finset (k →ₗ[ℝ] ℂ)) (x : k) :
    P.compactWallPhase hh A x = compactDirectionalPhase A x N := by
  have he (s : ℝ) : P.compactWallChart hh (0,s) = s • N := by
    apply Subtype.ext
    rw [P.compactWallChart_apply]
    exact zero_add _
  unfold compactWallPhase symmetricWallDerivative rankOneWallDerivative compactDirectionalPhase
  simp_rw [he]

variable (hc : R.IsCompactCartan (P.inverseCayleyCartan hh.1))
  [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]
  {A : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)} {β : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}

local notation "Δ₁" => ((insert β A : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "Δ₂" => ((insert (-β) A : Finset _) : Set (k →ₗ[ℝ] ℂ))

include hα in
set_option maxHeartbeats 1900000 in
/-- After transporting the denominator, both orientations have the same sign. -/
theorem compactWallPhase_mul_jumpSum (hA : R.IsPositiveSystem k Δ₁)
    (hB : R.IsPositiveSystem k Δ₂) (lam : k →ₗ[ℝ] ℂ) (x y : k) :
    P.compactWallPhase hh (insert β A) x * P.compactWallJumpSum hh hc Δ₁ Δ₂ lam y =
      -∑ j : R.compactWeylGroup k with
          discreteSeriesWeylInverse hc j N = R.compactCartanCorootGenerator β ∨
          discreteSeriesWeylInverse hc j N = -R.compactCartanCorootGenerator β,
        compactDirectionalPhase (insert β A) (discreteSeriesWeylInverse hc j x)
          (R.compactCartanCorootGenerator β) * Complex.exp (lam (discreteSeriesWeylInverse hc j y)) := by
  rw [P.compactWallJumpSum_eq_oriented hh hα hc R.isInnerType_of_connectedSpace hA hB,
    P.compactWallPhase_eq_directional, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, mul_comm _ (discreteSeriesWeylDet hc j),
    ← compactDirectionalPhase_weyl hc hA, ← mul_assoc, oriented_phase]
  split <;> simp only [neg_mul, zero_mul, neg_zero]
  rfl

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
