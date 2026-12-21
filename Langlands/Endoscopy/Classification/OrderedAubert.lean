import Langlands.Endoscopy.Classification.OrderedJacquet

/-! # Ordered endoscopic transfer and the Aubert comparison on the packet system -/

namespace Langlands.Endoscopy.Classification
open Packet
universe u v w i g r o a l

/-- Inputs at one representative. The three model comparisons are on single
groups. Both orbital descent and the translated test lifts are unsigned. -/
def PacketTable.Transfers.OrderedCuts.Inputs
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : D.OrderedCuts x s) (M : B.Models) : Prop :=
  M.Induction x s Y.ambient ∧
  M.Induction (D.choice x s).pos.key 0 Y.pos ∧
  M.Induction (D.choice x s).neg.key 0 Y.neg ∧
  Y.rows.Signs ∧ Y.Realizes ∧ Y.PreservesSupport ∧ Y.Descent ∧ Y.SmoothTransfer ∧ Y.Lifts

/-- Conditional on the component models, the Weyl count and the geometric
and character inputs at every representative, supply the ordered comparison
for the same packet system and Aubert family. -/
def OrderedAubertStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (K : Option (Quadratic W)) (n : ℕ) (U : (L.table K).AubertFamily.{u,v,w,i,g,r,o,l} n)
    (x : Key K), x.G.degree ≤ n → x.G.CoTempered x.ψ →
    ∀ M : (L.table K).Models, U.J = (L.table K).duality M →
      (∀ s, ∃ Y : (L.transfer K).OrderedCuts x s, Y.Inputs M) →
      ∀ s, (L.transfer K).EndoscopicAubert x U.J s

end Langlands.Endoscopy.Classification
