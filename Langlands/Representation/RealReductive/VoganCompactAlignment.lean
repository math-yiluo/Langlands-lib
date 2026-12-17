import Langlands.Representation.RealReductive.VoganCompactQuotients
import Langlands.Representation.RealReductive.PositiveCartanChamber
import Langlands.Representation.RealReductive.ComplexifiedPositiveAdjointForm

/-! # Alignment of imaginary compact directions by trace maximization -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open Langlands.Algebra.IsPositiveAdjointForm
open scoped TensorProduct
open private adjoint_trace_derivatives secondDeriv_nonpos_at_max from
  Langlands.Representation.RealReductive.PositiveCartanChamber
open private involutionTraceForm_bracket_adjoint from
  Langlands.Representation.RealReductive.CartanOrbitMinimum
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganLieResolution
/-- Commuting directions with no opposite signs on simultaneous real root spaces. -/
structure Aligned {L : Type*} [LieRing L] [LieAlgebra ℂ L] (D X : L) : Prop where
  commute : ⁅X,D⁆ = 0
  signs : ∀ (Y : L) (a b : ℝ), Y ≠ 0 → ⁅X,Y⁆ = (a : ℂ) • Y → ⁅D,Y⁆ = (b : ℂ) • Y → 0 ≤ a * b
end VoganLieResolution

namespace RealReductiveGroup
open VoganLieResolution
local notation "L" => R.lieAlgebra
local notation "B" => involutionTraceForm R.dagger
local notation "ι" => R.compactTmul Complex.I

private theorem re_compact (Y : R.kAlgebra) : reTensor L Y.val ∈ R.realKAlgebra := by
  suffices ∀ c : ℂ, reTensor L (c • Y.val) ∈ R.realKAlgebra by simpa using this 1
  have hY := Y.property
  change Y.val ∈ R.kAlgebra.toSubmodule at hY
  rw [kAlgebra_toSubmodule_eq_span] at hY
  generalize Y.val = y at hY ⊢
  induction hY using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨U,hU,rfl⟩ := hy
    intro c
    change reTensor L (c • ((1 : ℂ) ⊗ₜ[ℝ] U)) ∈ R.realKAlgebra
    rw [TensorProduct.smul_tmul',reTensor_tmul]
    exact R.realKAlgebra.smul_mem _ hU
  | zero => intro c; simp
  | add _ _ _ _ hu hv =>
    intro c
    rw [smul_add,map_add]; exact R.realKAlgebra.add_mem (hu c) (hv c)
  | smul a _ _ hu => intro c; rw [smul_smul]; exact hu _

private theorem eigen_parts (X : R.realKAlgebra) (Y : R.kAlgebra) (a : ℝ)
    (h : ⁅ι X,Y⁆ = (a : ℂ) • Y) :
    ⁅X.val,reTensor L Y.val⁆ = a • imTensor L Y.val ∧
    ⁅X.val,imTensor L Y.val⁆ = -(a • reTensor L Y.val) := by
  have he : ⁅Complex.I ⊗ₜ[ℝ] X.val,Y.val⁆ = (a : ℂ) • Y.val := congrArg Subtype.val h
  rw [← one_tmul_re_add_I_tmul_im Y.val] at he
  rw [lie_add (Complex.I ⊗ₜ[ℝ] X.val : R.complexLieAlgebra) ((1 : ℂ) ⊗ₜ[ℝ] reTensor L Y.val)
    (Complex.I ⊗ₜ[ℝ] imTensor L Y.val),LieAlgebra.ExtendScalars.bracket_tmul,
    LieAlgebra.ExtendScalars.bracket_tmul,Complex.I_mul_I,mul_one,one_tmul_re_add_I_tmul_im,Complex.coe_smul] at he
  have hi := (congrArg (imTensor L) he).trans (map_smul (imTensor L) a Y.val)
  have hr := (congrArg (reTensor L) he).trans (map_smul (reTensor L) a Y.val)
  simp only [map_add,reTensor_tmul,imTensor_tmul,Complex.I_re,Complex.I_im,
    Complex.neg_re,Complex.neg_im,Complex.one_re,Complex.one_im,neg_zero,zero_smul,one_smul,
    neg_one_smul,zero_add,add_zero] at hi hr
  exact ⟨hi,by rw [← hr,neg_neg]⟩

private theorem alignment_of_maximum (X D : R.realKAlgebra)
    (hm : ∀ (Z : R.realKAlgebra) (t : ℝ),
      B (R.adjoint (R.exp (t • Z.val)) X.val : A) D.val ≤ B (X.val : A) D.val) :
    Aligned (ι D) (ι X) := by
  have ht (Z : R.realKAlgebra) : B (⁅Z.val,X.val⁆ : L) D.val = 0 ∧
      B (⁅Z.val,⁅Z.val,X.val⁆⁆ : L) D.val ≤ 0 := by
    let f (t : ℝ) := B (R.adjoint (R.exp (t • Z.val)) X.val : A) D.val
    obtain ⟨hd,hs⟩ := adjoint_trace_derivatives R X.val Z.val D.val
    have hf (t : ℝ) : f t ≤ f 0 := by
      simpa only [f,zero_smul,R.exp_zero,map_one,LinearEquiv.coe_one,id_eq] using hm Z t
    constructor
    · have he := (show IsLocalMax f 0 from Filter.Eventually.of_forall hf).hasDerivAt_eq_zero (hd 0)
      simpa only [zero_smul,R.exp_zero,map_one,LinearEquiv.coe_one,id_eq] using he
    · have hfun : deriv f = _ := funext fun t => (hd t).deriv
      have hle := secondDeriv_nonpos_at_max (fun t => (hd t).differentiableAt) hf
      rwa [hfun,hs.deriv] at hle
  have hdag (V : R.realKAlgebra) : R.daggerLie V = -V.val := Subtype.ext (R.mem_realKAlgebra.mp V.property)
  constructor
  · have hc : ⁅X.val,D.val⁆ = 0 := by
      let Z : R.realKAlgebra := ⁅X,D⁆
      have he := (ht Z).1
      rw [← lie_skew Z.val X.val,NegMemClass.coe_neg,map_neg,LinearMap.neg_apply,
        involutionTraceForm_bracket_adjoint,hdag X,neg_lie,NegMemClass.coe_neg,
        map_neg,neg_neg] at he
      by_contra hn
      exact (involutionTraceForm_self_pos R.dagger_isPositive
        (show (Z.val : A) ≠ 0 from fun hz => hn (Subtype.ext hz))).ne' he
    apply Subtype.ext
    change ⁅Complex.I ⊗ₜ[ℝ] X.val,Complex.I ⊗ₜ[ℝ] D.val⁆ = 0
    rw [LieAlgebra.ExtendScalars.bracket_tmul,hc,TensorProduct.tmul_zero]
  · intro Y a b hy ha hb
    by_cases hb0 : b = 0
    · simp [hb0]
    let Z : R.realKAlgebra := ⟨reTensor L Y.val,re_compact Y⟩
    let W := imTensor L Y.val
    obtain ⟨hx,_⟩ := eigen_parts X Y a ha
    obtain ⟨hd,hd'⟩ := eigen_parts D Y b hb
    have hw : (W : A) ≠ 0 := by
      intro hz
      have hw' : imTensor L Y.val = 0 := Subtype.ext hz
      rw [hw',lie_zero,eq_neg_iff_add_eq_zero,zero_add] at hd'
      have hr := (smul_eq_zero.mp hd').resolve_left hb0
      apply hy
      apply Subtype.ext
      have he := one_tmul_re_add_I_tmul_im Y.val
      rw [hw',hr,TensorProduct.tmul_zero,TensorProduct.tmul_zero,zero_add] at he
      exact he.symm
    have he := (ht Z).2
    rw [involutionTraceForm_bracket_adjoint,hdag Z,neg_lie,← lie_skew Z.val X.val,
      ← lie_skew Z.val D.val,neg_neg,show ⁅X.val,Z.val⁆ = a • W from hx,
      show ⁅D.val,Z.val⁆ = b • W from hd] at he
    simp only [NegMemClass.coe_neg,SetLike.val_smul,map_neg,map_smul,LinearMap.neg_apply,
      LinearMap.smul_apply,smul_eq_mul] at he
    apply nonneg_of_mul_nonneg_left _ (involutionTraceForm_self_pos R.dagger_isPositive hw)
    rw [mul_neg,← mul_assoc,mul_comm b a] at he
    exact neg_nonpos.mp he

/-- On a compact set stable under left compact one-parameter subgroups, one can
align a translate of the second direction with the first one. -/
theorem exists_aligned_compact (D X : R.realKAlgebra) (S : Set R.maximalCompact)
    (hs : IsCompact S) (hne : S.Nonempty)
    (hm : ∀ k ∈ S, ∀ (Z : R.realKAlgebra) (t : ℝ), R.maximalCompactOneParameter Z.property t * k ∈ S) :
    ∃ k ∈ S, Aligned (ι D) (R.compactPair.ad k (ι X)) := by
  let F (k : R.maximalCompact) := B (R.adjoint (k : G) X.val : A) D.val
  have hF : Continuous F := by
    have hu : Continuous (fun k : R.maximalCompact => R.toUnits (k : G)) :=
      R.isClosedEmbedding.continuous.comp continuous_subtype_val
    have ha : Continuous (fun k : R.maximalCompact => (R.adjoint (k : G) X.val : A)) := by
      simp only [R.coe_adjoint_apply]
      exact ((Units.continuous_val.comp hu).mul continuous_const).mul (Units.continuous_val.comp hu.inv)
    exact (((involutionTraceForm R.dagger).flip (D.val : A)).continuous_of_finiteDimensional).comp ha
  obtain ⟨k,hk,hmax⟩ := hs.exists_isMaxOn hne hF.continuousOn
  let Y : R.realKAlgebra := ⟨R.maximalCompactAdjoint k X.val,R.maximalCompactAdjoint_mem_realKAlgebra k X.property⟩
  refine ⟨k,hk,alignment_of_maximum Y D ?_⟩
  intro Z t
  have he : F (R.maximalCompactOneParameter Z.property t * k) ≤ F k := hmax (hm k hk Z t)
  simp only [F,Subgroup.coe_mul,map_mul,LinearEquiv.mul_apply] at he
  exact he

end RealReductiveGroup
end Langlands.RealReductive
