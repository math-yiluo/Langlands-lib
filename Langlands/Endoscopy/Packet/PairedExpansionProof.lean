import Langlands.Endoscopy.Packet.InductionStatement

/-! # Grouping a paired character expansion by support -/

namespace Langlands.Endoscopy.Packet.Induction

universe g b p t

/-- Each class contributes its character weighted by the sum of all pairings
on its fibre, including those of repeated occurrences. -/
theorem pairedExpansion : PairedExpansionStatement.{g,b,p,t} := by
  classical
  intro G B _ P Test d Θ u
  unfold ScalarComparison.expansion
  apply congrArg (fun f : Test → ℂ => d • f)
  rw [← Fintype.sum_fiberwise P.toSupport (fun i => P.pairing i u • Θ (P.toSupport i))]
  refine Finset.sum_congr rfl fun s _ => ?_
  let e : {i // P.toSupport i = s} ≃ P.Fiber s.val :=
    Equiv.subtypeEquivRight fun _ => Subtype.ext_iff
  rw [PairedPacket.fiberSum, Finset.sum_smul]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [i.property]
  rfl

end Langlands.Endoscopy.Packet.Induction
