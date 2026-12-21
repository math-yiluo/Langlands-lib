import Langlands.Endoscopy.CoTempered.StarSteps

/-! # Assembling the induction using the assigned Aubert row -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter
open scoped Classical
universe u g r i o w t v k a l s n f j₁ b e j m z

private theorem sumSingle {n : ℕ} (f : Fin n → ℕ) (h : n = 1) (j : Fin n) :
    (List.ofFn f).sum = f j := by
  subst n
  fin_cases j
  simp

set_option maxHeartbeats 2000000 in
theorem starSteps : StarStepsStatement.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z} := by
  intro rules lem V _ _ L G U assigned packet Λ S W _ ok input
  let B := L.table G.extension
  let Case := StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W ok
  let row := fun c : Case => Classical.choice (input c)
  have obtainLifts (c : Case) :
      ∃ D : JacquetSwap.{u,g,max g r,i,o,w,t,v,k,s} c.blocks (row c).T.L,
        StarStepLifts.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z} L (G := G)
          c (row c).P (row c).T D := by
    have lower : c.pres.residual.G.degree < c.key.G.degree := by
      rw [c.pres.balance, sumSingle _ c.T.one c.T.j]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos (by decide)
        (Nat.mul_pos (B.C.lPos _) (B.C.arthurPos _)))
    have bound : c.pres.residual.G.degree ≤ G.degree := by
      rcases (row c).bound with h | h
      · exact lower.le.trans (le_of_eq (congrArg Index.degree h))
      · exact (lower.trans h).le
    let A := U.source c.pres.residual bound (row c).co
    obtain ⟨D,hi,hr,hj,hk,hg,hπ⟩ := lem.swap c.blocks (row c).T.L A U.J
      (assigned _ _ _) (L.presents _ _) (L.presents _ _) (row c).independent
      ((row c).exchange bound) (row c).basis (row c).fixed ((row c).middle bound)
    exact ⟨D,(row c).lifts bound D hi hr hj hk hg hπ⟩
  choose D lift using obtainLifts
  refine ⟨fun c => (row c).P, fun c => (lift c).initial, ?_, ?_, ?_, ?_⟩
  · intro c hn
    let T := (row c).T
    exact ⟨T.system, (D c).occ, rules.criterion T.spectrum
      (fun σ b d _ _ => TableOcc.gen_sq T.L σ b d) T.top,
      (lift c).first hn, (D c).values c.lengthParity⟩
  · intro c hn C hc
    exact lem.packetA rules.criterion rules.ascend lem.stepA lem.caseC.initial lem.caseC.raw
      lem.caseC.zeta lem.expansion lem.tensor lem.spectrum lem.block lem.segment
      c C hc (row c).T (D c) ((lift c).even hn C hc)
  · intro c hn C hc
    exact lem.packetB rules.criterion rules.odd lem.stepB lem.sum c C hc
      (row c).T (D c) (row c).previous ((lift c).odd hn C hc)
  · intro c hn C hc
    have hx : L.PacketInput c.key.G := by
      rcases (row c).bound with h | h
      · rw [h]
        exact packet
      · exact ⟨fun ψ _ => packet.2 _ h ψ, fun H lt => packet.2 H (lt.trans h)⟩
    obtain ⟨A⟩ := (lift c).mixed hn C hc
    exact (lem.packetC lem.caseC L c C hc hx A).2

end Langlands.Endoscopy.CoTempered
