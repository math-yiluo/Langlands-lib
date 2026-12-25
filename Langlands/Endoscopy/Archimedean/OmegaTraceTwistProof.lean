import Langlands.Endoscopy.Archimedean.OmegaRepresentation

/-! # Trace identities for scalar modifications -/

noncomputable section
open MeasureTheory Langlands.RealReductive Langlands.Archimedean

namespace Langlands.Endoscopy.Archimedean

universe u v w

namespace OmegaRepresentation

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] {B : TwistedSpace G X} {ω ω' : G →* ℂ}
  {π : OmegaRepresentation.{u,v,w} B ω} {δ : X} {μ : Measure G} {f : X → ℂ} {c d : ℂ}

theorem HasTrace.unique (hc : π.HasTrace δ μ f c) (hd : π.HasTrace δ μ f d) : c = d := by
  obtain ⟨T, _, rfl, hT⟩ := hc
  obtain ⟨S, _, rfl, hS⟩ := hd
  have h : T = S := ContinuousLinearMap.ext fun x => (hT x).2.trans (hS x).2.symm
  rw [h]

variable (π) (M : Multiplier B ω ω') (δ μ f c)

theorem hasTrace_modify : (π.modify M).HasTrace δ μ f c ↔
    π.HasTrace δ μ (fun γ => M.factor γ * f γ) c := by
  have integrand (x : π.ordinary.Space) :
      (fun h : (⊤ : Subgroup G) => f (B.left h δ) • (π.modify M).ordinary.action h
        ((π.modify M).op δ x)) =
      (fun h : (⊤ : Subgroup G) => (M.factor (B.left h δ) * f (B.left h δ)) •
        π.ordinary.action h (π.op δ x)) := by
    funext h
    change f (B.left h δ) • M.char h • π.ordinary.action h (M.factor δ • π.op δ x) = _
    rw [M.left, map_smul, ← mul_smul, ← mul_smul, mul_assoc, mul_comm (f _)]
  unfold HasTrace HasTwistedTraceOn
  refine exists_congr fun T => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall_congr' fun x => ?_
  rw [integrand x]
  exact Iff.rfl

theorem hasTrace_modify_inv : (π.modify M).HasTrace δ μ (fun γ => (M.factor γ)⁻¹ * f γ) c ↔
    π.HasTrace δ μ f c := by
  rw [hasTrace_modify]
  simp only [mul_inv_cancel_left₀ (M.nonzero _)]

end OmegaRepresentation

theorem omegaTraceTwist : OmegaTraceTwistStatement.{u,v,w} := by
  intro G X _ _ _ _ B ω ω' π M δ μ f c
  exact ⟨fun hc _ hd => hc.unique hd, π.hasTrace_modify δ μ f c M,
    π.hasTrace_modify_inv δ μ f c M⟩

end Langlands.Endoscopy.Archimedean
