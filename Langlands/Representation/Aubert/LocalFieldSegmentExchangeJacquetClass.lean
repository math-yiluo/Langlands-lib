import Langlands.Representation.Aubert.LocalFieldSegmentJacquetModels
import Langlands.Representation.Aubert.General.LocalFieldMatrixJacquetClassExchange

/-! The exact full Jacquet classes in segment Aubert exchange. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option maxRecDepth 310

namespace Langlands.Aubert.LocalFieldGraded

open _root_.CategoryTheory GeneralLinear Geometric SmoothRep
open SmoothRep.FiniteLengthGrothendieckGroup
open AllFieldBZ (LocalFieldPackage)
open AllFieldBZ.LocalFieldPackage.TopologicalData
open AllFieldBZ.Classification (SegmentFullJacquetStatement)
open CuspidalSupport (conjugatesLevi_reversePermutation)
open General.RationalPointFamily.GL

universe u v

theorem segmentJacquet_signedAubert {K : LocalFieldPackage.{u}} (T : K.TopologicalData)
    (hFull : SegmentFullJacquetStatement.{u,max (u + 1) v} K T)
    (Δ : Segment.{max (u + 1) v,u} T)
    (h : LocalFieldMatrixParabolicExactLength.{u,v} T Δ.degree)
    (πZ πS : letI := T.topology;
      SmoothRep.{0,u,max (u + 1) v} ℂ (GeneralLinear Δ.degree K.Carrier))
    (hZ : T.IsSegmentSocle Δ πZ) (hS : T.IsSegmentHead Δ πS)
    (hZL : letI := T.topology; πZ.HasFiniteLength) (hSL : letI := T.topology; πS.HasFiniteLength) :
    letI := T.topology
    let B := BlockShape.uniform Δ.length Δ.rank Δ.rank_pos
    let D := localFieldMatrixAlternatingOperator T Δ.degree h
    let j := map (LocalFieldData.normalizedJacquetFunctor.{u,max (u + 1) v} T B)
      (h B).2.2.1 (h B).2.2.2
    let z := ofRepresentation πZ hZL
    let s := ofRepresentation πS hSL
    let ε : ℤ := (-1) ^ (Δ.degree - B.length)
    j (D z) = j (ε • s) := by
  let := T.topology
  intro B D j z s ε
  have hPair := matrixSegmentEndpointJacquetReversal.{u,max (u + 1) v}
    T hFull Δ πZ πS hZ hS
  exact localFieldMatrixJacquet_signed_eq_of_equiv.{u,v} (F := K.Carrier)
    T Δ.degree_pos h B πZ πS hZL hSL hPair.1 hPair.2

end Langlands.Aubert.LocalFieldGraded
