import Langlands.Representation.RealReductive.Bridge.ClozelTraceScalingStatement
import Langlands.Analysis.OperatorTraceProof

namespace Langlands.RealReductive.Bridge
open Langlands.Analysis.OperatorIdeals MeasureTheory

universe u v

theorem clozelTraceScaling : ClozelTraceScalingStatement.{u,v} := by
  intro X _ V _ _ _ action μ f B t a b h
  obtain ⟨T, ht, rfl, hT⟩ := h
  refine ⟨(a * b) • T, isTraceClass_smul _ _ ht, operatorTrace_smul _ _ ht, ?_⟩
  intro x
  have e : (fun g => (a * f g) • action g ((b • B) x)) =
      fun g => (a * b) • (f g • action g (B x)) := by
    funext g
    rw [smul_apply, map_smul, smul_smul, smul_smul, mul_right_comm]
  rw [e, smul_apply, (hT x).2, integral_smul]
  exact ⟨(hT x).1.smul _, rfl⟩

end Langlands.RealReductive.Bridge
