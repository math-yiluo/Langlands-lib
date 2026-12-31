import Langlands.Endoscopy.GlobalPacket.Exhaustion.RangeTransfer
import Langlands.Endoscopy.GlobalPacket.Exhaustion.AbsentTransferProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.BlockModelsProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.EllipticTransferProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.ProperTransferProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.ResidualSupportProof
import Langlands.Endoscopy.GlobalPacket.SelectionProof
import Langlands.Endoscopy.GlobalPacket.EvenOrbit

/-! # Integrating counted packets along the three arithmetic branches -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7200
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 220000
open scoped CategoryTheory.MonObj Classical
open Langlands.Stabilization.Global

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe k v r w m n q b d a u₁ u₂ u₃ o

theorem rangeTransfer : RangeTransferStatement.{k,v,r,w,m,n,q,b,d,a,u₁,u₂,u₃,o} := by
  intro counted discrete F _ _ E _ _ _ _ N c T C S G M A _ _ _ _ _ κ H _ _ J Y rows I D₀ R
    hb hsep hrig hi compare h
  have proper : ProperComparison.{k,v,r,w,b,d} S G M H Y rows := by
    intro ψ hp L hl hm
    exact properTransfer.{v,w+1,r,0,0,w,b,d,u₁,u₂,u₃,o} (M ψ) G.D G.T.transfer.val
      (G.P.t ψ) (G.P.c ψ) H Y (rows ψ) G.σ hl (h.proper ψ hp L hl hm)
  apply (counted discrete blockModels selectionTest evenOrbit S G M H I Y rows
    h.presented proper h.involutions).1 D₀ compare h.cover h.compact
  intro ψ hn measureData hMeasure L hl hm
  apply Or.inl
  apply ellipticTransfer.{k,v,w+1,r,0,0,w,b,d,a} ellipticSupport G.P R hb hsep hrig ψ
    (M ψ) G.D G.T.transfer.val H Y (rows ψ) G.σ measureData hl (hi L hl)
  · exact Or.inr (((residualSupport S G H (G.D.level L hl) R hb hsep hrig (hi L hl)
      (h.residual L hl) ψ (G.P.t ψ)).2 (Or.inl hn)).1)
  · by_cases had : S.Admissible ψ
    · exact h.stable ψ had measureData hMeasure L hl hm
    · have ha : S.Absent ψ := ⟨had, hn⟩
      obtain ⟨⟨O, group, fin, order, hw⟩, away⟩ := (h.absent ψ ha).2 L hl hm
      exact absentTransfer.{v,w+1,r,0,0,w,b,d,a} (M ψ) G.T.transfer.val (G.P.c ψ)
        Y (rows ψ) G.σ L (h.presented.2.2 ψ ha) (h.absent ψ ha).1 O order hw away measureData

end Langlands.Endoscopy.GlobalPacket.Exhaustion
