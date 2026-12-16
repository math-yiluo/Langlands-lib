import Langlands.Endoscopy.Packet.InductionCountingProof

/-! # Grouping the operator expansion by target class -/

namespace Langlands.Endoscopy.Packet.Induction

universe m g a b l p k t

/-- Each target class contributes its common operator scalar once for each
occurrence in the target packet. -/
theorem scalarExpansion : ScalarExpansionStatement.{m,g,a,b,l,p,k,t} := by
  classical
  intro M G A B _ _ L P D hm hd Test d Θ c
  obtain ⟨_, _, hcard, hw⟩ := counting D hm hd
  have hmult (s : P.Support) :
      Fintype.card {j // D.constituent j = s} = P.multiplicity s.val := by
    rw [← Nat.card_eq_fintype_card, ← hcard s, PairedPacket.multiplicity,
      ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => Subtype.ext_iff)
  unfold ScalarComparison.expansion
  apply congrArg (fun f : Test → ℂ => d • f)
  rw [← Fintype.sum_fiberwise D.constituent (fun j => D.weight c j • Θ (D.constituent j))]
  refine Finset.sum_congr rfl fun s _ => ?_
  calc
    _ = ∑ _ : {j // D.constituent j = s}, D.scalar c s • Θ s := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw c, Function.comp_apply, j.property]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, hmult, mul_smul, Nat.cast_smul_eq_nsmul]

end Langlands.Endoscopy.Packet.Induction
