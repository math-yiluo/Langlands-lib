import Langlands.Representation.RealReductive.CompactCharacterComponents
import Langlands.Representation.RealReductive.CompactCartanIdentityComponentProof
import Langlands.Representation.RealReductive.IdentityComponentCompactCartan
import Langlands.Representation.RealReductive.CompactCartanConjugacy
import Langlands.Representation.RealReductive.CartanThetaConjugacy
import Langlands.Representation.RealReductive.AbelianCartanWeylIntegration

/-! # Representatives of components normalizing a compact Cartan -/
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
variable (ht : R.IsCompactCartan t)
variable {U : Subgroup G} [U.Normal] (hU : Subgroup.connectedComponentOfOne G ≤ U)
local notation "H" => Subgroup.connectedComponentOfOne G

include ht hU in
theorem exists_compactNormalizerRep (q : G ⧸ U) :
    ∃ a : G, (a : G ⧸ U) = q ∧ a ∈ R.maximalCompact ∧ R.conjSubalgebra a t = t := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨a,ha⟩ := (compactCartanIdentityComponent R).2.1 (g : G ⧸ H)
  have hq : ((a : G) : G ⧸ U) = (g : G ⧸ U) := QuotientGroup.eq.mpr (hU (QuotientGroup.eq.mp ha))
  have hat : R.IsCompactCartan (R.conjSubalgebra a t) := by
    refine ⟨R.isCartanSubalgebra_conjSubalgebra a ht.1, ?_⟩
    rintro _ ⟨X,hX,rfl⟩
    exact R.maximalCompactAdjoint_mem_realKAlgebra a (ht.2 hX)
  obtain ⟨b,hb⟩ := R.identityComponent.exists_conjSubalgebra_eq_of_isCompactCartan
    (R.isCompactCartan_identityComponentCartan _ hat) (R.isCompactCartan_identityComponentCartan t ht)
  let m := (b : H)
  have hm : (m : G) ∈ R.maximalCompact := by
    have h : m ∈ R.identityComponent.maximalCompact := b.property
    rw [(compactCartanIdentityComponent R).2.2.2.2] at h
    exact h
  refine ⟨m.val * a.val, ?_, R.maximalCompact.mul_mem hm a.property, ?_⟩
  · rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr (hU m.property), one_mul, hq]
  apply conjSubalgebra_eq_of_mapsTo
  intro X hX
  rw [map_mul, LinearEquiv.mul_apply]
  let Y := R.identityComponentLieAlgEquiv.symm (R.adjoint a X)
  have hY : Y ∈ R.identityComponentCartan (R.conjSubalgebra a t) := by
    change R.identityComponentLieAlgEquiv Y ∈ R.conjSubalgebra a t
    rw [show R.identityComponentLieAlgEquiv Y = _ from LieEquiv.apply_symm_apply _ _]
    exact ⟨X,hX,rfl⟩
  have he : R.identityComponent.adjoint m Y ∈ R.identityComponentCartan t := by
    rw [← hb]
    exact ⟨Y,hY,rfl⟩
  change R.identityComponentLieAlgEquiv (R.identityComponent.adjoint m Y) ∈ t at he
  rw [R.identityComponentLieAlgEquiv_adjoint, show R.identityComponentLieAlgEquiv Y = _ from
    LieEquiv.apply_symm_apply _ _] at he
  exact he

/-- A section of the quotient with values in the compact normalizer. -/
def compactNormalizerRep (q : G ⧸ U) : G := (exists_compactNormalizerRep ht hU q).choose

theorem compactNormalizerRep_spec (q : G ⧸ U) :
    QuotientGroup.mk (compactNormalizerRep ht hU q) = q ∧ compactNormalizerRep ht hU q ∈ R.maximalCompact ∧
    R.conjSubalgebra (compactNormalizerRep ht hU q) t = t :=
  (exists_compactNormalizerRep ht hU q).choose_spec

local notation "r" => compactNormalizerRep ht hU

include ht hU in
set_option maxHeartbeats 1600000 in
theorem fullCompactCharacterSum_eq_conjugates [Finite (G ⧸ U)]
    (hu : ∀ g ∈ U, ∃ m ∈ H, ∀ x : t, R.adjoint g x = R.adjoint m x)
    (hc : ∀ g : G, (∀ x : t, R.adjoint g x = x) → g ∈ U)
    (h₀ : R.zeroGroup = ⊤) (S : Finset (t →ₗ[ℝ] ℂ)) (hs : R.IsPositiveSystem t (S : Set _))
    (lam : t →ₗ[ℝ] ℂ) (Θ : G → ℂ)
    (hΘ : R.IsCompactCartanCharacterFormula t lam S (fun z => Θ z))
    (x : t) (hr : R.IsRegular (R.exp x)) :
    R.fullCompactCharacterSum t S lam x = (Real.sqrt |R.weylDiscriminant (R.exp x)| : ℂ) *
      ∑ᶠ q, Θ ((r q)⁻¹ * R.exp x * r q) := by
  have ha := fun q : G ⧸ U => (compactNormalizerRep_spec ht hU q).2.2
  rw [fullCompactCharacterSum_eq_sum ht r (fun q => (compactNormalizerRep_spec ht hU q).1)
    (fun q => (compactNormalizerRep_spec ht hU q).2.1) ha hU hu hc]
  let := Fintype.ofFinite (G ⧸ U)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  let a := (r q)⁻¹
  let g : R.zeroGroup := ⟨a * R.exp x * a⁻¹, by rw [h₀]; trivial⟩
  have he : R.exp ((R.cartanConjLieEquiv (ha q)).symm x : R.lieAlgebra) = (g : G) := by
    rw [R.coe_cartanConjLieEquiv_symm, R.exp_adjoint_eq]
  have hreg : R.IsRegular (g : G) := (R.isRegular_mul_conj_iff a _).mpr hr
  rw [← normalized_eq_compactCharacterWeylSum ht h₀ hs hΘ g _ he hreg]
  change (Real.sqrt |R.weylDiscriminant (a * R.exp x * a⁻¹)| : ℂ) * Θ (a * R.exp x * a⁻¹) = _
  rw [R.weylDiscriminant_mul_conj, show a⁻¹ = r q from inv_inv _]

end RealReductiveGroup
end Langlands.RealReductive
