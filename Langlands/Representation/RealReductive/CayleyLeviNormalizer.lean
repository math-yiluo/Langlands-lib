import Langlands.Representation.RealReductive.CayleyLeviOrbit
import Langlands.Representation.RealReductive.CartanWeylDenominator
import Langlands.Representation.RealReductive.CompactCartanRootReflection

/-! # All compact Levi normalizer actions occur on the wall -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open scoped TensorProduct Classical
open Langlands.LinearLieGroup
namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {h : LieSubalgebra ℝ R.lieAlgebra}

open private lieAlgebraTraceForm_adjoint from Langlands.Representation.RealReductive.CartanWeylDenominator
open private lieAlgebraTraceForm_self_neg from Langlands.Representation.RealReductive.CompactCartanRootReflection
open private trace_compactDirection_cartan trace_compactDirection_neg from
  Langlands.Representation.RealReductive.RealCartanInverseCayleyRoot

/-- An action of a Cartan normalizer element in the full maximal compact subgroup. -/
def IsFullCompactCartanAction (R : RealReductiveGroup 𝔸 G) (t : LieSubalgebra ℝ R.lieAlgebra)
    (d : t →ₗ[ℝ] t) : Prop :=
  ∃ g : G, g ∈ R.maximalCompact ∧ ∀ X : t, R.adjoint g (X : R.lieAlgebra) = (d X : R.lieAlgebra)

set_option maxHeartbeats 1000000 in
theorem exists_discreteSeriesWeylInverse_of_mapsTo [ConnectedSpace G]
    {t : LieSubalgebra ℝ R.lieAlgebra} (ht : R.IsCompactCartan t) {g : G}
    (hg : ∀ X ∈ t, R.adjoint g X ∈ t) :
    ∃ j : R.compactWeylGroup t, ∀ X : t,
      (discreteSeriesWeylInverse ht j X : R.lieAlgebra) = R.adjoint g X := by
  have he : R.conjSubalgebra g t = t := conjSubalgebra_eq_of_mapsTo hg
  let M := weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup t)
  let n : M := ⟨g, by
    refine ⟨?_, Subgroup.mem_normalizer_iff.mpr fun a => (R.mem_compactCartanSubgroup_conj_iff he a).symm⟩
    rw [connectedComponentOfOne_eq_top]
    trivial⟩
  let j : R.compactWeylGroup t := QuotientGroup.mk n⁻¹
  refine ⟨j, fun X => ?_⟩
  have h1 : (QuotientGroup.mk (j.out * n) : R.compactWeylGroup t) = 1 := by
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']
    unfold j
    rw [QuotientGroup.mk_inv, inv_mul_cancel]
  generalize hn : j.out * n = n₀ at h1
  rw [QuotientGroup.eq_one_iff, weylConjugation_ker] at h1
  have hf : R.adjoint ((j.out : G) * g) X = X := by
    rw [R.adjoint_eq_self_iff_commute]
    apply Langlands.LinearLieGroup.commute_of_forall_commute_exp
    intro r
    have hb := (compactCartanCharacterData R t ht).1 (r • X)
    have hh := Subgroup.mem_centralizer_iff.mp h1.2 _ hb
    rw [← hn] at hh
    have hx := congrArg (fun y : G => (R.toUnits y : 𝔸)) hh.symm
    simp only [map_mul, Units.val_mul, R.coe_toUnits_exp] at hx
    rw [map_mul, Units.val_mul]
    exact hx
  rw [discreteSeriesWeylInverse, R.coe_cartanConjLieEquiv_symm]
  apply (R.adjoint (j.out : G)).injective
  rw [R.adjoint_adjoint_inv]
  rw [map_mul, LinearEquiv.mul_apply] at hf
  exact hf.symm

namespace RealCartanRootTriple
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "N" => P.inverseCayleyNormal (And.left hh)
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "T" => P.inverseCayleyTangent (And.left hh)
local notation "A" => P.wallLeviCartanEquiv hh hα ht Q hQ
local notation "J" => P.wallLeviTangent hh hα ht Q hQ
variable {S : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)}
  {β : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
  (ha : R.IsPositiveSystem (P.inverseCayleyCartan hh.1) ((insert β S : Finset _) : Set _))
  (hg : R.compactCartanCorootGenerator β = P.inverseCayleyNormal hh.1)
local notation "Δ" => ((insert β S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "D" => P.wallLeviWeylMap hh hα ht Q hQ

variable (hb : R.IsPositiveSystem (P.inverseCayleyCartan hh.1) ((insert (-β) S : Finset _) : Set _))

include ha hg hb in
set_option maxHeartbeats 1800000 in
theorem adjoint_normal_of_wall_tangent {g : G} (hK : g ∈ R.maximalCompact)
    (hs : ∀ x : B, ∃ y : B, R.adjoint g (J y : R.lieAlgebra) = (J x : R.lieAlgebra)) :
    R.adjoint g P.compactDirection = P.compactDirection ∨
    R.adjoint g P.compactDirection = -P.compactDirection := by
  have hr := IsPositiveSystem.isRoot R _ ha (show β ∈ Δ from Finset.mem_insert_self _ _)
  have hn : ¬R.IsCompactRoot k β := by
    rw [P.eq_inverseCayleyRoot_of_generator hh ht hr hg]
    exact P.not_isCompactRoot_inverseCayleyRoot hh
  obtain ⟨X,hX,hreg⟩ := exists_compactRegular_of_adjacent ht ha hb hn
  have htang (Z : k) (hZ : β Z = 0) : ∃ y : B, R.adjoint g (J y : R.lieAlgebra) = Z := by
    obtain ⟨y,hy⟩ := hs ((A).symm ((P.compactWallChart hh).symm Z).1)
    rw [P.wallLeviTangent_proj hh hα ht Q hQ hr hg Z hZ] at hy
    exact ⟨y,hy⟩
  obtain ⟨y,hy⟩ := htang X hX
  have hm : R.adjoint g P.compactDirection ∈ k := by
    apply R.mem_cartan_of_commute_of_compactRegular ht ha hreg
    · exact R.maximalCompactAdjoint_mem_realKAlgebra ⟨g,hK⟩ (ht.2 (N).property)
    rw [← hy, ← R.adjoint_lie,
      show ⁅(J y : R.lieAlgebra), P.compactDirection⁆ = 0 from
        lie_eq_zero_of_isCartanSubalgebra ht.1 (J y).property (N).property, map_zero]
  obtain ⟨z,hz,r,he⟩ := (P.mem_inverseCayleyCartan hh.1 _).mp hm
  let u : rankOneRootKernel α := ⟨z,hz⟩
  obtain ⟨v,hv⟩ := hs ((A).symm u)
  change R.adjoint g (J v : R.lieAlgebra) = (T (A ((A).symm u)) : R.lieAlgebra) at hv
  rw [LinearEquiv.apply_symm_apply] at hv
  change R.adjoint g (J v : R.lieAlgebra) = (z : R.lieAlgebra) at hv
  have hp := lieAlgebraTraceForm_adjoint R g P.compactDirection (J v)
  rw [he, hv, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    trace_compactDirection_cartan P hh.1 z, smul_zero, add_zero,
    show R.lieAlgebraTraceForm P.compactDirection (J v) = 0 from
      trace_compactDirection_cartan P hh.1 (A v).val] at hp
  have hz0 : (z : R.lieAlgebra) = 0 := by
    by_contra hne
    exact (lieAlgebraTraceForm_self_neg R (ht.2 (T u).property) hne).ne hp
  rw [hz0, zero_add] at he
  have hd := lieAlgebraTraceForm_adjoint R g P.compactDirection P.compactDirection
  rw [he, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc] at hd
  have hs2 : r ^ 2 = 1 := mul_right_cancel₀ (trace_compactDirection_neg P).ne
    (by rw [sq, one_mul]; exact hd)
  rcases sq_eq_one_iff.mp hs2 with e|e <;> simp [he, e]

variable [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]

include ha hg hb in
set_option maxHeartbeats 2200000 in
theorem mem_wallLeviActions_iff [ConnectedSpace G] (d : B →ₗ[ℝ] B) :
    d ∈ P.wallLeviActions hh hα ht Q hQ β ↔ Q.zeroLevi.IsFullCompactCartanAction B d := by
  constructor
  · intro hd
    have hr := IsPositiveSystem.isRoot R _ ha (show β ∈ Δ from Finset.mem_insert_self _ _)
    obtain ⟨m,hm,he⟩ := P.exists_representative_of_mem_wallLeviActions hh hα ht Q hQ hg hr hd
    exact ⟨m⁻¹,Q.zeroLevi.maximalCompact.inv_mem hm,he⟩
  rintro ⟨m,hm,he⟩
  have hi : Function.Injective d := by
    intro x y hxy
    apply Subtype.ext
    apply (Q.zeroLevi.adjoint m).injective
    rw [he, he, hxy]
  have hact (x : B) : R.adjoint (m : G) (J x : R.lieAlgebra) = (J (d x) : R.lieAlgebra) := by
    apply Subtype.ext
    rw [coe_adjoint_apply, P.wallLeviTangent_val, P.wallLeviTangent_val, ← he,
      coe_adjoint_apply, Q.zeroLevi_toUnits_apply]
  have hs (x : B) : ∃ y : B, R.adjoint (m : G) (J y : R.lieAlgebra) = (J x : R.lieAlgebra) := by
    obtain ⟨y,rfl⟩ := LinearMap.injective_iff_surjective.mp hi x
    exact ⟨y,hact y⟩
  rw [Q.zeroLevi_maximalCompact] at hm
  have hn := P.adjoint_normal_of_wall_tangent hh hα ht Q hQ ha hg hb (g := (m : G)) hm hs
  have hmap : ∀ X ∈ k, R.adjoint (m : G) X ∈ k := by
    intro X hX
    obtain ⟨z,hz,r,heq⟩ := (P.mem_inverseCayleyCartan hh.1 X).mp hX
    let x := (A).symm ⟨z,hz⟩
    have hx : (z : R.lieAlgebra) = J x := by
      change _ = (T (A ((A).symm ⟨z,hz⟩)) : R.lieAlgebra)
      rw [LinearEquiv.apply_symm_apply]
      rfl
    rw [heq, hx, map_add, hact, map_smul]
    apply (k).add_mem (J (d x)).property
    apply (k).smul_mem
    rcases hn with h1|h1
    · rw [h1]; exact (N).property
    · rw [h1]; exact (k).neg_mem (N).property
  obtain ⟨j,hj⟩ := exists_discreteSeriesWeylInverse_of_mapsTo ht hmap
  have hf : j ∈ P.wallNormalFiber hh ht β := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hg]
    rcases hn with h1|h1
    · exact Or.inl (Subtype.ext ((hj N).trans h1))
    · exact Or.inr (Subtype.ext ((hj N).trans h1))
  apply Finset.mem_image.mpr
  refine ⟨j,hf,?_⟩
  have hr := IsPositiveSystem.isRoot R _ ha (show β ∈ Δ from Finset.mem_insert_self _ _)
  apply LinearMap.ext
  intro x
  apply P.wallLeviTangent_injective hh hα ht Q hQ
  rw [P.wallLeviTangent_weylMap hh hα ht Q hQ hg hr hf]
  exact Subtype.ext ((hj (J x)).trans (hact x))

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
