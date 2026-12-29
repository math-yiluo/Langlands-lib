import Langlands.Endoscopy.SimultaneousTransfer.OrdinaryInductionTrace
import Langlands.Endoscopy.SimultaneousTransfer.InductionKernel

noncomputable section

namespace Langlands.Endoscopy.SimultaneousTransfer.ParabolicChart

open MeasureTheory HarmonicAnalysis JacquetLanglands Aubert.General BaseChange

universe u v

/-- Specialize the chart calculation using evaluation of the actual smooth sections. -/
theorem ordinaryInductionTrace_of_inductionTrace
    (ht : InductionTraceStatement.{u,u,v,max u v}) : OrdinaryInductionTraceStatement.{u,v} := by
  intro G _ _ _ _ _ _ _ _ _ _ P M U _ h hU hu C dg _ dm _ hi hj hr hw hh σ hσ hπ f φ hφ
  have hj' : ∀ m, C.j m = C.i m := fun m => (hj m).trans (hi m).symm
  have hmul : ∀ m n, (C.root (m * n) : ℂ) = (C.root m : ℂ) * C.root n := by
    intro m n
    rw [hh, hh, hh, map_mul, Units.val_mul]
  let : SecondCountableTopology M := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let ρ := inducingRepresentation h hU σ
  have hρ (p : P) (v : σ) : ρ p v =
      (C.root (h.projection p) : ℂ) • σ.representation (h.projection p) v := by
    change ((HaarModulus.closedHalfCharacter U hU P h.le_normalizer p : ℂˣ) : ℂ) •
      σ.representation (h.projection p) v = _
    rw [closedHalfCharacter_eq_comp_projection h hU hu, MonoidHom.comp_apply, hh]
  let Y : C.InducedModel σ.representation ((normalizedInductionFunctor h hU).obj σ).representation
      1 1 := by
    refine { ev := fun g => { toFun := fun w => Induction.eval P ρ w g
                              map_add' := fun _ _ => rfl
                              map_smul' := fun _ _ => rfl }
             injective := ?_
             translate := fun _ _ _ => rfl
             twist := fun _ _ => rfl
             covariance := ?_
             full := ?_ }
    · exact fun _ _ e => Subtype.ext (Subtype.ext e)
    · intro m u g w
      let u' : U := ⟨u.val, hr ▸ u.property⟩
      let p : P := ⟨m, h.levi_le m.2⟩ * ⟨u', h.unipotent_le u'.2⟩
      rw [hi]
      change Induction.eval P ρ w (p.val * g) = _
      have hp : h.projection p = m := h.projection_mul m u'
      exact (w.1.2 p g).trans ((hρ p _).trans (by rw [hp]; rfl))
    · intro F hF J hJ
      have cov : ∀ (p : P) g, F (p.val * g) = ρ p (F g) := by
        intro p g
        let u : C.U := ⟨(h.projection p).val⁻¹ * p.val, hr.symm ▸ h.projection_inv_mul_mem p⟩
        rw [hρ, ← hF (h.projection p) u g, hi]
        simp only [u, mul_inv_cancel_left]
      exact ⟨Induction.smoothFunctionOf P ρ F cov J hJ, fun _ => rfl⟩
  simpa only [twistedDistribution_one] using ht C dg dm (fun _ => rfl) hj' hw hmul _ _ hσ hπ
    1 1 Y f φ hφ

/-- Ordinary character evaluation for normalized smooth induction in Iwasawa coordinates. -/
theorem ordinaryInductionTrace : OrdinaryInductionTraceStatement.{u,v} :=
  ordinaryInductionTrace_of_inductionTrace inductionTrace

end Langlands.Endoscopy.SimultaneousTransfer.ParabolicChart
