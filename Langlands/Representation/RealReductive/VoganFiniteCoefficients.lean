import Langlands.Representation.RealReductive.VoganCoefficientOperators
import Langlands.Representation.RealReductive.CompactCartanWeylSubgroup

/-! # Finite dimensionality from common compact derivatives -/

noncomputable section
open Topology Filter
namespace Langlands.RealReductive
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "K" => R.maximalCompact
local notation "E" => C(K,ℂ)

set_option synthInstance.maxHeartbeats 100000 in
private theorem eventually_small_translation
    (op : R.realKAlgebra →ₗ[ℝ] (C(R.maximalCompact,ℂ) →L[ℂ] C(R.maximalCompact,ℂ))) (k : K) :
    ∀ᶠ y in 𝓝 k, ∃ X : R.realKAlgebra, ‖op X‖ < 1 / 2 ∧
      y = k * R.maximalCompactOneParameter X.property 1 := by
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  have := moduleNormedRing_completeSpace A
  let e : R.realKAlgebra.toSubmodule ≃ₗ[ℝ] R.compactLieAlgebra :=
    (Submodule.equivMapOfInjective R.lieAlgebra.toSubmodule.subtype
      Subtype.val_injective R.realKAlgebra.toSubmodule).trans
        (LinearEquiv.ofEq _ _ R.compactLieAlgebra_eq_map_realKAlgebra.symm)
  let S := op.comp e.symm.toLinearMap
  have hs : ∀ᶠ X in 𝓝 (0 : R.compactLieAlgebra), ‖S X‖ < 1 / 2 :=
    (S.continuous_of_finiteDimensional.norm.continuousAt.eventually
      (gt_mem_nhds (by simp)))
  let h := R.isExpLieAlgebra_compactUnits
  let j := R.compactUnitsEquiv
  let c := h.chart (j k)
  have hk : j k ∈ c.source := h.chartedSpace.mem_chart_source _
  have ht : Tendsto j (𝓝 k) (𝓝 (j k)) := j.continuous.continuousAt
  have hc : Tendsto c (𝓝 (j k)) (𝓝 0) := by
    rw [← h.chart_self (j k)]
    exact c.continuousAt hk
  filter_upwards [ht.eventually (c.open_source.eventually_mem hk),
    (hc.comp ht).eventually hs] with y hy hy'
  refine ⟨e.symm (c (j y)),hy',j.injective ?_⟩
  rw [map_mul]
  have he (X : R.compactLieAlgebra) :
      j (R.maximalCompactOneParameter (e.symm X).property 1) = h.expG X := by
    apply Subtype.ext
    change R.toUnits (R.exp ((1 : ℝ) • ((e.symm X : R.realKAlgebra) : R.lieAlgebra))) = _
    rw [one_smul,R.toUnits_exp]
    change _ = Langlands.LinearLieGroup.expUnit A (X : A)
    congr 1
    exact congrArg Subtype.val (e.apply_symm_apply X)
  rw [he]
  exact (c.left_inv hy).symm

/-- A finite set of sample points determines every continuous function satisfying
the given common system of derivative identities. -/
theorem exists_determining_set
    (op : R.realKAlgebra →ₗ[ℝ] (C(R.maximalCompact,ℂ) →L[ℂ] C(R.maximalCompact,ℂ))) :
    ∃ s : Finset (K), ∀ f : (E), (∀ (X : R.realKAlgebra) (k : K) (t : ℝ),
      HasDerivAt (fun r => f (k * R.maximalCompactOneParameter X.property r))
        (op X f (k * R.maximalCompactOneParameter X.property t)) t) →
      (∀ k ∈ s, f k = 0) → f = 0 := by
  let U (k : K) := {y | ∃ X : R.realKAlgebra, ‖op X‖ < 1 / 2 ∧
    y = k * R.maximalCompactOneParameter X.property 1}
  obtain ⟨s,hs⟩ := CompactSpace.elim_nhds_subcover U (eventually_small_translation op)
  refine ⟨s,fun f hf hz => ?_⟩
  have h : ‖f‖ ≤ 1 / 2 * ‖f‖ := by
    apply (f.norm_le (by positivity : 0 ≤ 1 / 2 * ‖f‖)).mpr
    intro y
    have hy : y ∈ ⋃ k ∈ s, U k := by rw [hs]; trivial
    obtain ⟨k,hk,X,hX,rfl⟩ := Set.mem_iUnion₂.mp hy
    have h0 := (R.isPairTangent_maximalCompactOneParameter X.property).1
    have hd := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _ => (hf X k t).hasDerivWithinAt)
      (fun t _ => ((op X f).norm_coe_le_norm _).trans ((op X).le_opNorm f))
    rw [h0,mul_one,hz k hk,sub_zero] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right hX.le (norm_nonneg _))
  exact norm_le_zero_iff.mp (by linarith)

end RealReductiveGroup

namespace VoganCharacterData
variable (γ : VoganCharacterData R) (Q : VoganThetaParabolic R)
  (P : ParabolicPair Q.levi.group) (δ : P.zeroLeviSubgroup →* ℂˣ) (ν : P.ComplexDual)
local notation "K" => Q.levi.group.maximalCompact

/-- Span of compact coefficients from inducing-character vectors of fine types. -/
def fineCoefficientSpace : Submodule ℂ C(K,ℂ) :=
  Submodule.span ℂ {f | ∃ μ : VoganCompactType.{u,v,w} Q.levi.group, γ.IsFineCompactType Q P δ ν μ ∧
    ∃ x : μ.module.Space, x ≠ 0 ∧
      (∀ m : P.zeroLeviSubgroup, ∃ hm : m.1 ∈ K, μ.module.groupAction ⟨m,hm⟩ x = (δ m : ℂ) • x) ∧
      ∃ l : Module.Dual ℂ μ.module.Space, f = μ.rightCoefficient l x}

variable {γ Q P δ ν}

theorem HasThetaStableData.finite_coefficientSpace (h : γ.HasThetaStableData Q P δ ν) :
    FiniteDimensional ℂ (fineCoefficientSpace.{u,v,w} γ Q P δ ν) := by
  obtain ⟨T,hT⟩ := h.coefficient_operators.{u,v,w}
  obtain ⟨s,hs⟩ := RealReductiveGroup.exists_determining_set T
  let W := fineCoefficientSpace.{u,v,w} γ Q P δ ν
  let ev : W →ₗ[ℂ] (s → ℂ) := LinearMap.pi fun i =>
    (ContinuousMap.evalCLM ℂ (i : K)).toLinearMap.comp W.subtype
  apply FiniteDimensional.of_injective ev
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro f hf
  apply Subtype.ext
  apply hs f.val _ (fun k hk => congrFun hf ⟨k,hk⟩)
  intro X k t
  have hm := f.property
  change f.val ∈ fineCoefficientSpace.{u,v,w} γ Q P δ ν at hm
  unfold fineCoefficientSpace at hm
  generalize (f : C(K,ℂ)) = g at hm ⊢
  induction hm using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨μ,hμ,x,hx,hm,l,rfl⟩ := hf
    rw [← hT μ hμ x hx hm l X]
    simp only [VoganCompactType.rightCoefficient_apply,map_mul,Module.End.mul_apply]
    exact μ.hasDerivAt_compactCoefficient X x (l.comp (μ.module.groupAction k)) t
  | zero => simp; exact hasDerivAt_const t (0 : ℂ)
  | add f g _ _ ihf ihg =>
    simp only [map_add,ContinuousMap.add_apply]
    exact ihf.add ihg
  | smul c f _ ih =>
    simp only [map_smul,ContinuousMap.smul_apply,smul_eq_mul]
    exact ih.const_mul c

end VoganCharacterData
end Langlands.RealReductive
