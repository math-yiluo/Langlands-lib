import Langlands.Global.HermitianUnitaryTopology
import Langlands.BaseChange.FiniteAlgebraAnalyticNorm
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-! # First variations of families of real frame isometries -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
open Langlands.Shimura Module
open scoped _root_.Topology

namespace Langlands.Global.WeilSiegel
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem strictDerivative_of_evaluations {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (f : E → V →L[ℝ] V) (D : E → V → V)
    (ht : ∀ x, ∃ d : E →L[ℝ] V, HasStrictFDerivAt (fun z => f z x) d 0 ∧ ∀ z, d z = D z x) :
    ∃ M : E →L[ℝ] V →L[ℝ] V, HasStrictFDerivAt f M 0 ∧ ∀ z x, M z x = D z x := by
  let ι := Fin (finrank ℝ V)
  let b := finBasis ℝ V
  let T : (ι → V) →L[ℝ] (V →L[ℝ] V) :=
    ((b.constr (M' := V) ℝ).trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  choose d hd he using ht
  have hb : HasStrictFDerivAt (fun z i => f z (b i)) (ContinuousLinearMap.pi (fun i => d (b i))) 0 :=
    hasStrictFDerivAt_pi.mpr (fun i => hd (b i))
  have h := T.hasStrictFDerivAt.comp (0 : E) hb
  have hf : (fun z => T (fun i => f z (b i))) = f := by
    funext z
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    exact b.constr_basis ℝ _ i
  rw [hf] at h
  refine ⟨_,h,?_⟩
  intro z x
  have hx := h.clm_apply (hasStrictFDerivAt_const x (0 : E))
  have hdx := hx.hasFDerivAt.unique (hd x).hasFDerivAt
  have hze := DFunLike.congr_fun hdx z
  simpa only [add_apply,ContinuousLinearMap.comp_apply,
    zero_apply,map_zero,zero_add,ContinuousLinearMap.flip_apply,he] using hze

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
    {τ : AlgebraInvolution ℝ A} {a : A}
local notation "X" => (A × A × A)
local notation "U" => frameUnitary τ a

/-- A first variation at the identity, expressed by evaluation on triples.
The derivative is strict in the parameters for each fixed triple. -/
structure HasFrameVariation (f : E → frameUnitary τ a) (D : E → X → X) : Prop where
  one : f 0 = 1
  eval : ∀ x, ∃ d : E →L[ℝ] X, HasStrictFDerivAt (fun z => (f z).val x) d 0 ∧ ∀ z, d z = D z x

variable {f g : E → frameUnitary τ a} {D G : E → A × A × A → A × A × A}

/-- Evaluation on a basis gives a strict derivative in the full operator space. -/
theorem HasFrameVariation.operator (h : HasFrameVariation f D) :
    ∃ M : E →L[ℝ] X →L[ℝ] X,
      HasStrictFDerivAt (fun z => (f z).val.toLinearMap.toContinuousLinearMap) M 0 ∧
      ∀ z x, M z x = D z x :=
  strictDerivative_of_evaluations _ _ h.eval

omit [FiniteDimensional ℝ A] in
/-- Parameters may be selected by continuous linear maps. -/
theorem HasFrameVariation.comp (h : HasFrameVariation f D) (p : F →L[ℝ] E) :
    HasFrameVariation (fun z => f (p z)) (fun z => D (p z)) := by
  refine ⟨by rw [map_zero,h.one],?_⟩
  intro x
  obtain ⟨d,hd,he⟩ := h.eval x
  have hh : HasStrictFDerivAt (fun z => (f z).val x) d (p 0) := by rwa [map_zero]
  exact ⟨_,hh.comp (0 : F) p.hasStrictFDerivAt,fun z => he (p z)⟩

/-- At the identity, the first variations of factors add. -/
theorem HasFrameVariation.mul (h : HasFrameVariation f D) (k : HasFrameVariation g G) :
    HasFrameVariation (fun z => f z * g z) (fun z x => D z x + G z x) := by
  refine ⟨by rw [h.one,k.one,one_mul],?_⟩
  intro x
  obtain ⟨M,hM,hD⟩ := h.operator
  obtain ⟨d,hd,hG⟩ := k.eval x
  refine ⟨_,hM.clm_apply hd,?_⟩
  intro z
  rw [add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,h.one,k.one,hD,hG,add_comm]
  rfl

/-- Fixed translation on the left acts linearly on the evaluation derivative. -/
theorem HasFrameVariation.translate (h : HasFrameVariation f D) (t : U) (x : X) :
    ∃ d : E →L[ℝ] X, HasStrictFDerivAt (fun z => (t * f z).val x) d 0 ∧
      ∀ z, d z = t.val (D z x) := by
  obtain ⟨d,hd,he⟩ := h.eval x
  refine ⟨_,t.val.toLinearMap.toContinuousLinearMap.hasStrictFDerivAt.comp (0 : E) hd,?_⟩
  intro z
  rw [ContinuousLinearMap.comp_apply,he]
  rfl

private local instance : TopologicalSpace (Module.End ℝ X) := moduleTopology ℝ _
private local instance : IsModuleTopology ℝ (Module.End ℝ X) := ⟨rfl⟩

/-- The first variation implies continuity at the center in the isometry group topology. -/
theorem HasFrameVariation.continuousAt (h : HasFrameVariation f D) : ContinuousAt f 0 := by
  let : NormedRing (Module.End ℝ X) := BaseChange.finiteAlgebraNormedRing ℝ _
  let : NormedAlgebra ℝ (Module.End ℝ X) := BaseChange.finiteAlgebraNormedAlgebra ℝ _
  let : CompleteSpace (Module.End ℝ X) := FiniteDimensional.complete ℝ _
  apply (isEmbedding_frameUnitaryGL τ a).continuousAt_iff.mpr
  apply Units.isOpenEmbedding_val.isEmbedding.continuousAt_iff.mpr
  obtain ⟨M,hM,_⟩ := h.operator
  let T : (X →L[ℝ] X) →ₗ[ℝ] (Module.End ℝ X) := LinearMap.toContinuousLinearMap.symm.toLinearMap
  exact T.continuous_of_finiteDimensional.continuousAt.comp hM.hasFDerivAt.continuousAt

end Langlands.Global.WeilSiegel
