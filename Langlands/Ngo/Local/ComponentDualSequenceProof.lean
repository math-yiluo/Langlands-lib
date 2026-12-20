import Langlands.Ngo.Local.ComponentDualSequence
import Langlands.Ngo.Local.CameralBoundaryProof
import Langlands.Ngo.Local.PicardComponentDualProof

/-! # Computing the dual of the geometric component sequence -/

noncomputable section
universe u v r t z
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor Langlands.Topology
open scoped CategoryTheory.MonObj CategoryTheory.Obj Langlands.GroupScheme.HenselianComponents

namespace Langlands.Ngo.Local

set_option maxHeartbeats 2500000 in
theorem componentDualSequence : ComponentDualSequenceStatement.{u,v,r,t,z} := by
  intro K L _ _ _ _ _ _ _ D I _ θ π C _ _ ρ y b
  let _ := discResidue K
  intro s hb hc τ F M f hf ht G H _ _ _ d l sec hsur hsec hseq
  obtain ⟨J, i, hi, hJc, hJs, hJa, P, U, hP, hU, hfin, hr, hbij, hm, hm', δ, p, hq, hδ,
    hp, hinj, hker, hfk, hps, hgs, hex, e, he, hu, hd, himg, hN⟩ := hseq
  let A := CommAlgCat.of (CommRingCat.of K) K
  let X := (Picard.functorOfTwists ht J).obj A
  let Y := (Picard.functorOfTwists ht G).obj A
  let : TopologicalSpace X := P.geometricTopology
  let : TopologicalSpace Y := U.geometricTopology
  let c := componentProjection X
  have hbd := cameralBoundary D θ π ρ y b s hb hc f hf G l sec hsur hsec (c.comp δ) e hd
  have hdual := picardComponentDual.{v,u,t,r,_,_,_,z} D θ π ρ y b s hb hc f hf δ p
    hq.continuous hgs hex e (fun m => (hbd m).1)
  exact ⟨J, i, hi, hJc, hJs, hJa, P, U, hP, hU, hfin, hr, hbij, hm, hm', δ, p, hq, hδ,
    hp, hinj, hker, hfk, hps, hgs, hex, e, he, hu, hd, himg, hN, hdual⟩

end Langlands.Ngo.Local
