import Langlands.Ngo.Local.CameralDuals
import Langlands.Ngo.Local.ComponentDualSequenceProof
import Langlands.Ngo.Local.ArithmeticActionProof

/-! # Duals and transport for the normalized component calculation -/

noncomputable section
universe u v q z

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct Langlands.GroupScheme.HenselianComponents
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.IdentityComponent

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open CommutativeAlgebra.NormalizedCover FppfTorsor IntegralModel

set_option maxHeartbeats 3500000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem cameralDuals : CameralDualsStatement.{u,v,q,z} := by
  intro K _ _ D a _ x h G _ _ j hj hres F sec hsur hsec
  let π := cameralMonodromy D.datum x h
  let _ : Algebra (PowerSeries K) (monodromyField π) := inferInstance
  let _ : IsScalarTower (PowerSeries K) (LaurentSeries K) (monodromyField π) := inferInstance
  let _ := discResidue K
  have : IsAffineHom G.toGrp.X.hom := isAffineHom_of_isAffine _
  obtain ⟨r, s, hr, hs, hfin, hgal, hdim, hy, hθ, hπ, hc, hrel, hfrob, f, hf, hjb, hn⟩ := hres
  let y := genericBranch (C := cameralAlgebra a) (F := LaurentSeries K) (L := monodromyField π) r
  let ρ := cameralAction a
  let b := r.comp (normalizationMap a)
  have hb : ∀ w ∈ π.range, ∀ z, s (b (ρ w z)) = s (b z) := fun w hw z =>
    (congrArg (fun t => s (r t)) (normalizedAction_map a w z).symm).trans
      (hs w hw (normalizationMap a z))
  have ht := arithmeticAction.{u,v,q,z} D π ρ y hdim hy hθ hπ hfrob twistedTorsorStatement
    G.toGrp (weilLoop j) hjb
  refine ⟨r, s, hr, hs, hfin, hgal, hdim, hy, hθ, hπ, hc, hrel, hfrob, f, hf, hjb, ?_, ht⟩
  obtain ⟨hconn, hq, hg, H, hA, hS, d, hN, hB, he, hdisc, hseq⟩ := hn
  refine ⟨hconn, hq, hg, H, hA, hS, d, hN, hB, he, hdisc, ?_⟩
  exact componentDualSequence.{u,v,_,_,z} D (branchGalois π) π ρ y b s hb hc f hf
    twistedTorsorStatement _ (weilLoop j) sec hsur hsec hseq

end Langlands.Ngo.Local
