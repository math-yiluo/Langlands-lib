import Langlands.Representation.RealReductive.CosetTraceTwistStatement
import Langlands.Analysis.OperatorTraceProof
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Character twists of integrated coset traces -/

open Langlands.Analysis.OperatorIdeals MeasureTheory SemidirectProduct

namespace Langlands.RealReductive

universe u v w s

/-- Twisting the representation multiplies the test by the normal restriction of
the character and the resulting coset trace by its component value. -/
theorem cosetTraceTwist : CosetTraceTwistStatement.{u,v,w,s} := by
  intro G _ _ A _ V _ _ _ W _ _ _ φ P Q χ e he H _ _ μ f a fχ π σ h
  obtain ⟨_, T, hT, _, hInt⟩ := h
  let S := T.comp (P (inr a))
  have hS : IsTraceClass S := isTraceClass_precomp T _ hT
  refine ⟨operatorTrace S, ⟨S, hS, rfl, fun x => hInt (P (inr a) x)⟩, ?_⟩
  let z := (χ (inr a) : ℂ)
  let B : V →L[ℂ] W := z • e.toContinuousLinearMap
  let C := e.symm.toContinuousLinearMap
  obtain ⟨hQ, _, htr⟩ := operatorTraceCyclicity V W S B C hS
  refine ⟨(B.comp S).comp C, hQ, htr.trans ?_, ?_⟩
  · have hcomp : S.comp (C.comp B) = z • S := by
      ext x
      simp [B, C]
    rw [hcomp]
    exact operatorTrace_smul z S hS
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    have hfun : (fun g : H => f g • σ g (Q (inr a) (e x))) =
        (fun g : H => B (fχ g • π g (P (inr a) x))) := by
      funext g
      simp only [σ, π, MonoidHom.comp_apply, he, map_smul, B, z, fχ,
        smul_apply, ContinuousLinearEquiv.coe_coe, ← mul_smul]
      congr 1
      ring
    rw [hfun]
    obtain ⟨hi, hval⟩ := hInt (P (inr a) x)
    refine ⟨B.integrable_comp hi, ?_⟩
    change B (T (P (inr a) (e.symm (e x)))) = _
    rw [e.symm_apply_apply, hval, B.integral_comp_comm hi]

end Langlands.RealReductive
