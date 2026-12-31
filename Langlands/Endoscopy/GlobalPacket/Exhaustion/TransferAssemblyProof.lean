import Langlands.Endoscopy.GlobalPacket.Exhaustion.TransferAssembly
import Langlands.Endoscopy.GlobalPacket.Exhaustion.AssemblyResultsProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.EllipticSupportProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.EllipticTransferProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.ProperTransferProof

/-! # Transfer on the ordinary model of each simple site -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6900
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 220000
open scoped CategoryTheory.MonObj Classical
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe r u v w q t z k i p b m y v' p' r' g' d' w' m' n' a' u₁ u₂ u₃ o

theorem transferAssembly : TransferAssemblyStatement.{r,u,v,w,q,t,z,k,i,p,b,m,y,
    v',p',r',g',d',w',m',n',a',u₁,u₂,u₃,o} := by
  intro hmw hd hc hr hl F _ _ Idx A D X _ _ K ram I T S B P N d U W hi hs
  have hbase := assemblyResults.{r,u,v,w,q,t,z,k,i,p,b,m,y,v',p',r',g',d',w',m',n'}
    hmw hd hc hr hl U W hi hs
  refine ⟨hbase.1, ?_⟩
  intro A₀ E _ _ _ C n Φ O data
  obtain ⟨Y, hY, sites⟩ := hbase.2 A₀ Φ O data
  refine ⟨Y, hY, ?_⟩
  intro Z R Q J hb frames locals j G₀ G s a hpl
  have hu := sites Z R Q hb frames locals j hpl
  refine ⟨hu.1, hu.2.1, hu.2.2.1, ?_⟩
  intro L B' rows cover invol compact M terms
  let _ := Z.affine j.val
  let _ := Z.finiteType j.val
  apply hu.2.2.2 L cover invol compact M
  intro ψ measureData hμ V hv hV
  rcases terms ψ measureData hμ V hv hV with ⟨he, stable⟩ | lifted
  · exact Or.inl (ellipticTransfer.{k,v',p',r',g',d',w',m',n',a'} ellipticSupport
      Φ R hb Y.inputs.separates Y.inputs.rigid ψ (M ψ) G.D G.T.transfer.val a.H
      (_regular := a.M.classes) B' (rows ψ) G.σ measureData hv (Q.inducing j V hv) he stable)
  · exact Or.inr (properTransfer.{v',p',r',g',d',w',m',n',u₁,u₂,u₃,o}
      (M ψ) G.D G.T.transfer.val (Φ.t ψ) (Φ.c ψ) a.H (_regular := a.M.classes)
      B' (rows ψ) G.σ hv lifted)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
