import Langlands.Endoscopy.GlobalPacket.Exhaustion.CountedTrace
import Langlands.Endoscopy.GlobalPacket.Exhaustion.CountedAssemblyProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.AssemblyResultsProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.RangeTransferProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.ParameterTraceProof

/-! # Proof of the simultaneous counted and spectral comparison -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 13500000
set_option synthInstance.maxHeartbeats 260000
open scoped CategoryTheory.MonObj Classical
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral.Theorem

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe r u v w q t z k i p b m y v' r' w' m' n' q' b' d' a' u₁ u₂ u₃ o

theorem countedTrace : CountedTraceStatement.{r,u,v,w,q,t,z,k,i,p,b,m,y,
    v',r',w',m',n',q',b',d',a',u₁,u₂,u₃,o} := by
  intro hd F _ _ Idx A D X _ _ K ram I T S B P N d U W hi hs
  have hbase := assemblyResults.{r,u,v,w,q,t,z,k,i,p,b,m,y,v',w'+1,r',0,0,w',b',d'}
    spectralStabilization hd heckeConstituent heckeRealization HeckeSpectralLabels.laws U W hi hs
  refine ⟨hbase.1, ?_⟩
  intro A₀ E _ _ _ _ C n Φ O data
  obtain ⟨Y, hY, sites⟩ := hbase.2 A₀ Φ O (data.parameters U.aligned hbase.1.2.2.2.2.2.1)
  refine ⟨Y, hY, hY.single data.labels.unique, HeckeParameterSlice.result Y U.realizes.1, ?_⟩
  intro Z R Q J hb frames locals principal
  let _ := Z.affine
  let _ := Z.finiteType
  let J' := Q.family U.ordinary Y.W'
  have atSite := fun j => sites Z R Q hb frames locals j (principal j)
  refine ⟨fun j => ⟨(atSite j).1, (atSite j).2.1⟩,
    ⟨fun j => Classical.choice (atSite j).2.2.1⟩, ?_⟩
  intro L c T' src M sys rows inputs
  have integrated := fun j => rangeTransfer.{k,v',r',w',m',n',q',b',d',a',u₁,u₂,u₃,o}
    countedAssembly discreteRange (src j) (J'.stage j) (M j) (Q.model j).H
    (_regular := (Q.model j).M.classes) (sys j) (rows j) (D.C (P.site j.val)).invariant
    (J.stage j).D R hb Y.inputs.separates Y.inputs.rigid (Q.inducing j)
    ((atSite j).2.2.2 (L j)) (inputs j)
  choose π hπ using integrated
  refine ⟨π, hπ, parameterTrace U Y Q A₀ _ hY ?_⟩
  exact fun j => (hπ j).2.2.1

end Langlands.Endoscopy.GlobalPacket.Exhaustion
