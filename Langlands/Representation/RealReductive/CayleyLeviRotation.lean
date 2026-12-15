import Langlands.Representation.RealReductive.CayleyLeviSum
import Langlands.Representation.RealReductive.CayleyLeviClasses
import Langlands.Representation.RealReductive.CompactCartanRegularCentralizer

/-! # Rotation of compact Weyl representatives into the Levi -/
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

open private coroot_ne_zero from Langlands.Representation.RealReductive.RealCartanInverseCayley
open private compactDirection_lie compactDirection_lie_sum from
  Langlands.Representation.RealReductive.RealCartanRootReflection
namespace RealCartanRootTriple
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "N" => P.inverseCayleyNormal (And.left hh)
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "δ" => P.inverseCayleyRoot (And.left hh)
local notation "Wk" => R.compactWeylGroup k

/-- Root vector in the complexified coroot plane, for either choice of orientation. -/
def wallPlaneVector (a : ℂ) : R.complexLieAlgebra :=
  (1 : ℂ) ⊗ₜ[ℝ] (P.coroot : R.lieAlgebra) +
    a • ((1 : ℂ) ⊗ₜ[ℝ] (P.positive + R.daggerLie P.positive))

theorem wallPlaneVector_ne_zero {a : ℂ} (ha : a.re = 0) : P.wallPlaneVector a ≠ 0 := by
  intro he
  apply coroot_ne_zero P
  simpa [wallPlaneVector, TensorProduct.smul_tmul', R.complexLieAlgebraCoefficient_tmul, ha] using
    congrArg (R.complexLieAlgebraCoefficient Complex.reLm) he

set_option maxHeartbeats 1300000 in
theorem wallPlaneVector_mem : P.wallPlaneVector Complex.I ∈ R.rootSpace k δ ∧
    P.wallPlaneVector (-Complex.I) ∈ R.rootSpace k (-δ) := by
  rw [mem_rootSpace, mem_rootSpace, ← forall_and]
  intro x
  obtain ⟨z,hz,r,he⟩ := (P.mem_inverseCayleyCartan hh.1 x).mp x.property
  let W := P.positive + R.daggerLie P.positive
  let H : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (P.coroot : R.lieAlgebra)
  let S : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] W
  let X : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (x : R.lieAlgebra)
  have hH : ⁅X,H⁆ = -(2 * (r : ℂ)) • S := by
    dsimp only [X,H,S,W]
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, he, add_lie,
      lie_eq_zero_of_isCartanSubalgebra hh.1 z.property P.coroot.property, zero_add,
      smul_lie, compactDirection_lie P, P.coroot_value, smul_smul,
      ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Complex.real_smul, smul_eq_mul, mul_one]
    push_cast
    ring_nf
  have hW : ⁅(z : R.lieAlgebra), W⁆ = 0 := by
    dsimp only [W]
    rw [lie_add, P.positive_bracket, P.negative_bracket, hz, neg_zero, zero_smul, zero_smul, add_zero]
  have hS : ⁅X,S⁆ = (2 * (r : ℂ)) • H := by
    dsimp only [X,H,S]
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, he, add_lie, hW, zero_add,
      smul_lie, compactDirection_lie_sum P, smul_smul, ← TensorProduct.smul_tmul,
      TensorProduct.smul_tmul', Complex.real_smul, smul_eq_mul, mul_one]
    push_cast
    ring_nf
  change ⁅X,H + Complex.I • S⁆ = δ x • (H + Complex.I • S) ∧
    ⁅X,H + (-Complex.I) • S⁆ = -(δ x) • (H + (-Complex.I) • S)
  rw [P.inverseCayleyRoot_apply hh.1 x z r he]
  constructor
  · rw [lie_add X, lie_smul, hH, hS, smul_add,
      smul_smul, smul_smul, mul_assoc (2 * (r : ℂ)), Complex.I_mul_I, mul_neg_one,
      mul_comm Complex.I, add_comm]
  · rw [lie_add X, lie_smul, hH, hS, smul_add, smul_smul, smul_smul, neg_mul_neg,
      mul_assoc (2 * (r : ℂ)), Complex.I_mul_I, mul_neg_one, neg_mul, mul_comm Complex.I, add_comm]

set_option maxHeartbeats 1200000 in
theorem exists_wallPlaneVector_smul (j : Wk) (hj : discreteSeriesWeylInverse ht j N = N ∨
    discreteSeriesWeylInverse ht j N = -N) :
    ∃ a c : ℂ, a.re = 0 ∧ c ≠ 0 ∧ R.complexAdjoint (j.out : G) (P.wallPlaneVector Complex.I) =
      c • P.wallPlaneVector a := by
  let he := R.conjSubalgebra_eq_of_compactCartanWeylNormalizer ht j.out
  let γ := R.cartanConjForms he δ
  have hr : R.IsRoot k δ := (P.inverseCayleyRoot_isNoncompact hh).1.1.1
  have hor : γ = δ ∨ γ = -δ := P.weylRate_eq_inverseCayleyRoot_or_neg hh ht hr j
    (by rw [P.corootGenerator_inverseCayleyRoot hh ht]; exact hj)
  obtain ⟨a,ha,hm⟩ : ∃ a : ℂ, a.re = 0 ∧ P.wallPlaneVector a ∈ R.rootSpace k γ := by
    rcases hor with e|e
    · exact ⟨Complex.I, rfl, e.symm ▸ (P.wallPlaneVector_mem hh).1⟩
    · exact ⟨-Complex.I, by simp, e.symm ▸ (P.wallPlaneVector_mem hh).2⟩
  have hr' := (R.isRoot_cartanConjForms_iff he δ).mpr hr
  have hd : Module.finrank ℂ (R.rootSpace k γ) = 1 :=
    R.finrank_cartanRootSpace_eq_one ht.isThetaStableCartan hr'
  have hv : R.complexAdjoint (j.out : G) (P.wallPlaneVector Complex.I) ∈ R.rootSpace k γ :=
    (R.complexAdjoint_mem_rootSpace_conj_iff he δ _).mpr (P.wallPlaneVector_mem hh).1
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hd hm (P.wallPlaneVector_ne_zero ha),
    Submodule.mem_span_singleton] at hv
  obtain ⟨c,hc⟩ := hv
  refine ⟨a,c,ha,?_,hc.symm⟩
  intro hc₀
  rw [hc₀, zero_smul] at hc
  apply P.wallPlaneVector_ne_zero (a := Complex.I) rfl
  exact (R.complexAdjoint (j.out : G)).injective (hc.symm.trans (map_zero _).symm)

local notation "H₀" => (P.coroot : R.lieAlgebra)

set_option maxHeartbeats 1200000 in
theorem exists_wall_rotation_smul (j : Wk) (hj : discreteSeriesWeylInverse ht j N = N ∨
    discreteSeriesWeylInverse ht j N = -N) :
    ∃ t r : ℝ, 0 < r ∧ R.adjoint ((j.out : G) * R.exp (t • P.compactDirection)) H₀ = r • H₀ := by
  obtain ⟨a,c,ha,hc,hv⟩ := P.exists_wallPlaneVector_smul hh ht j hj
  let t := -c.arg / 2
  have hδ : δ (t • N) = -(c.arg * Complex.I) := by
    rw [P.inverseCayleyRoot_apply hh.1 _ 0 t (by simp; rfl)]
    dsimp only [t]
    push_cast
    ring
  have hp : Complex.exp (δ (t • N)) * c = (‖c‖ : ℂ) := by
    rw [hδ, Complex.exp_neg]
    calc
      _ = (Complex.exp (c.arg * Complex.I))⁻¹ * ((‖c‖ : ℂ) * Complex.exp (c.arg * Complex.I)) :=
        congrArg ((Complex.exp (c.arg * Complex.I))⁻¹ * ·) (Complex.norm_mul_exp_arg_mul_I c).symm
      _ = _ := by rw [mul_comm (‖c‖ : ℂ), inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
  let g := (j.out : G) * R.exp (t • P.compactDirection)
  have hrot : R.complexAdjoint g (P.wallPlaneVector Complex.I) =
      (‖c‖ : ℂ) • P.wallPlaneVector a := by
    have he := R.complexAdjoint_exp_apply_of_lie_eq_smul
      ((R.mem_rootSpace _).mp (P.wallPlaneVector_mem hh).1 (t • N))
    change R.complexAdjoint (R.exp (t • P.compactDirection)) _ = _ at he
    unfold g
    rw [R.complexAdjoint_mul_apply, he, map_smul, hv, smul_smul, hp]
  refine ⟨t, ‖c‖, norm_pos_iff.mpr hc, ?_⟩
  change R.adjoint g H₀ = _
  simpa [wallPlaneVector, TensorProduct.smul_tmul', R.complexLieAlgebraCoefficient_tmul,
    R.complexAdjoint_tmul, ha, Complex.mul_re] using
    congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hrot

include hQ in
set_option maxHeartbeats 1000000 in
theorem exists_wall_rotation (j : Wk) (hj : discreteSeriesWeylInverse ht j N = N ∨
    discreteSeriesWeylInverse ht j N = -N) :
    ∃ t : ℝ, (j.out : G) * R.exp (t • P.compactDirection) ∈ Q.zeroLeviSubgroup ∧
      (j.out : G) * R.exp (t • P.compactDirection) ∈ R.maximalCompact := by
  obtain ⟨t,r,hr,he⟩ := P.exists_wall_rotation_smul hh ht j hj
  let g := (j.out : G) * R.exp (t • P.compactDirection)
  have hK : g ∈ R.maximalCompact := R.maximalCompact.mul_mem
    (R.mem_maximalCompact_of_compactCartan_normalizer ht j.out.property)
    (R.exp_mem_maximalCompact (ht.2 (t • N : k).property))
  have hn : (H₀ : 𝔸) ≠ 0 := fun hzero => coroot_ne_zero P (Subtype.ext hzero)
  have hp := (Q.traceForm_self_pos_of_mem (P.corootInSplitPart Q hQ).property hn).ne'
  have htrace := R.traceForm_adjoint g H₀ H₀
  change R.adjoint g H₀ = r • H₀ at he
  rw [he, show ((r • H₀ : R.lieAlgebra) : 𝔸) = r • (H₀ : 𝔸) from rfl,
    traceForm_smul_left, traceForm_comm (H₀ : 𝔸), traceForm_smul_left, ← mul_assoc] at htrace
  have hs : r ^ 2 = 1 := mul_right_cancel₀ hp (by rw [sq, one_mul]; exact htrace)
  have hr1 : r = 1 := by rcases sq_eq_one_iff.mp hs with h1|h1 <;> linarith
  rw [hr1, one_smul] at he
  have hL := (P.mem_levi_iff_adjoint_coroot hh ht Q hQ g).mpr he
  exact ⟨t, ⟨hL, fun χ hχ => Q.sq_eq_one_of_mem_maximalCompact χ hχ ⟨g,hL⟩ hK⟩, hK⟩

local notation "J" => P.wallLeviTangent hh hα ht Q hQ
local notation "D" => P.wallLeviWeylMap hh hα ht Q hQ

variable [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]

set_option maxHeartbeats 1500000 in
/-- Every action in the wall sum is realized in the full compact subgroup of the Levi. -/
theorem exists_wallLeviWeylMap_representative {β : k →ₗ[ℝ] ℂ} (hr : R.IsRoot k β)
    (hg : R.compactCartanCorootGenerator β = N) {j : Wk} (hj : j ∈ P.wallNormalFiber hh ht β) :
    ∃ m : Q.zeroLeviSubgroup, m ∈ Q.zeroLevi.maximalCompact ∧
      ∀ x : B, Q.zeroLevi.adjoint m⁻¹ (x : Q.zeroLevi.lieAlgebra) =
        (D j x : Q.zeroLevi.lieAlgebra) := by
  have hor := (Finset.mem_filter.mp hj).2
  rw [hg] at hor
  obtain ⟨t,hm,hK⟩ := P.exists_wall_rotation hh ht Q hQ j hor
  let m : Q.zeroLeviSubgroup := ⟨_,hm⟩
  refine ⟨m, by rw [Q.zeroLevi_maximalCompact]; exact hK, ?_⟩
  intro x
  have hfix (y : k) : R.adjoint (R.exp (t • P.compactDirection)) (y : R.lieAlgebra) = y := by
    have hbr : ⁅P.compactDirection, (y : R.lieAlgebra)⁆ = (0 : ℝ) • (y : R.lieAlgebra) := by
      rw [zero_smul]
      exact lie_eq_zero_of_isCartanSubalgebra ht.1 (N).property y.property
    simpa using adjoint_exp_smul_of_lie_eq_smul hbr t
  have hact : R.adjoint (m : G) (J (D j x) : R.lieAlgebra) = (J x : R.lieAlgebra) := by
    change R.adjoint ((j.out : G) * R.exp (t • P.compactDirection)) _ = _
    rw [map_mul, LinearEquiv.mul_apply, hfix,
      P.wallLeviTangent_weylMap hh hα ht Q hQ hg hr hj, discreteSeriesWeylInverse,
      R.coe_cartanConjLieEquiv_symm, R.adjoint_adjoint_inv]
  apply (Q.zeroLevi.adjoint m).injective
  rw [Q.zeroLevi.adjoint_adjoint_inv]
  apply Subtype.ext
  have he := congrArg (fun y : R.lieAlgebra => (y : 𝔸)) hact.symm
  simp only [coe_adjoint_apply, P.wallLeviTangent_val] at he
  rw [coe_adjoint_apply, Q.zeroLevi_toUnits_apply]
  exact he

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
