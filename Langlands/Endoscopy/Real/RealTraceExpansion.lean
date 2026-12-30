import Langlands.Analysis.OperatorTraceStrongContinuity

/-! # A common countable expansion for vector and trace pairings -/

noncomputable section
set_option autoImplicit false
open Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace
namespace Langlands.Endoscopy.Real.HilbertSchur

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- One absolutely summable decomposition for both kinds of pairings with `T`. -/
structure TraceExpansion (T : E →L[ℂ] E) where
  I : Type u
  countable : Countable I
  x : I → E
  z : I → E
  summable : Summable (fun i => ‖z i‖ * ‖x i‖)
  trace : ∀ C : E →L[ℂ] E, operatorTrace (C.comp T) = ∑' i, ⟪z i,C (x i)⟫_ℂ
  pairing : ∀ a b : E, ⟪a,T b⟫_ℂ = ∑' i, ⟪a,x i⟫_ℂ * ⟪z i,b⟫_ℂ

namespace TraceExpansion

variable {T : E →L[ℂ] E}

/-- Factor through two Hilbert-Schmidt maps and discard zero summands. -/
theorem nonempty (hT : IsTraceClass T) : Nonempty (TraceExpansion T) := by
  obtain ⟨X,Y,hX,hY,rfl⟩ := traceClassFactorization E T hT
  obtain ⟨I,b,_⟩ := exists_hilbertBasis ℂ E
  let x (i : I) := X (b i)
  let z (i : I) := Y.adjoint (b i)
  have hs (L : E →L[ℂ] E) (hL : IsHilbertSchmidt L) : Summable (fun i => ‖L (b i)‖ ^ 2) := by
    obtain ⟨J,d,hd⟩ := hL
    exact (hilbertSchmidtBasisIndependence E E J I L d b).1.mp hd
  have habs : Summable (fun i => ‖z i‖ * ‖x i‖) := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun i => ?_) ((hs _ (isHilbertSchmidt_adjoint Y hY)).add (hs X hX))
    change ‖z i‖ * ‖x i‖ ≤ ‖z i‖ ^ 2 + ‖x i‖ ^ 2
    nlinarith [sq_nonneg (‖z i‖ - ‖x i‖),mul_nonneg (norm_nonneg (z i)) (norm_nonneg (x i))]
  let s := Function.support (fun i => ‖z i‖ * ‖x i‖)
  have hz (i : I) (hi : i ∉ s) : z i = 0 ∨ x i = 0 := by
    have h : ‖z i‖ * ‖x i‖ = 0 := not_ne_iff.mp hi
    simpa using h
  refine ⟨⟨s,habs.countable_support.to_subtype,fun i => x i,fun i => z i,habs.subtype s,?_,?_⟩⟩
  · intro C
    have hCX := isHilbertSchmidt_postcomp X C hX
    have hcyc := hilbertSchmidtProductTrace E E I I (C.comp X) Y b b hCX hY
    have hcomp := hilbertSchmidtProductTraceClass E E Y (C.comp X) hY hCX
    have hsub : Function.support (fun i => ⟪z i,C (x i)⟫_ℂ) ⊆ s := by
      intro i hi
      by_contra hn
      apply hi
      rcases hz i hn with h|h <;> simp [h]
    change operatorTrace ((C.comp X).comp Y) = _
    rw [(operatorTraceBasis E _ I b hcomp).2,← hcyc.2.2,tsum_subtype_eq_of_support_subset hsub]
    simp only [traceIn,x,z,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.comp_apply]
  · intro a c
    have hsub : Function.support (fun i => ⟪a,x i⟫_ℂ * ⟪z i,c⟫_ℂ) ⊆ s := by
      intro i hi
      by_contra hn
      apply hi
      rcases hz i hn with h|h <;> simp [h]
    rw [tsum_subtype_eq_of_support_subset hsub,ContinuousLinearMap.comp_apply,
      ← X.adjoint_inner_left,← b.tsum_inner_mul_inner (X.adjoint a) (Y c)]
    simp only [x,z,ContinuousLinearMap.adjoint_inner_left]

theorem trace_eq (D : TraceExpansion T) : operatorTrace T = ∑' i, ⟪D.z i,D.x i⟫_ℂ :=
  D.trace (ContinuousLinearMap.id ℂ E)

theorem summable_diagonal (D : TraceExpansion T) : Summable (fun i => ⟪D.z i,D.x i⟫_ℂ) :=
  D.summable.of_norm_bounded fun i => norm_inner_le_norm (D.z i) (D.x i)

end TraceExpansion
end Langlands.Endoscopy.Real.HilbertSchur
