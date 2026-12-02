import Langlands.AllField.Representation.Jacquet.Parabolic
import Langlands.Representation.Aubert.LocalFieldSegmentExchangeJacquet

/-! The two local-field presentations of the actual normalized Jacquet functor. -/

namespace Langlands.Aubert.LocalFieldGraded

open AllFieldBZ (LocalFieldPackage)
open AllFieldBZ.LocalFieldPackage.TopologicalData
open AllFieldBZ.Classification (SegmentFullJacquetStatement)
open GeneralLinear SmoothRep
open CuspidalSupport
open SmoothRep.FiniteLengthGrothendieckGroup

universe u v

private def ReverseJacquetPair {F : Type u} [Field F] [TopologicalSpace F]
    {n : ℕ} (B : BlockShape n)
    (J : SmoothRep.{0,u,v} ℂ (B.reverse.Levi F))
    (Y : SmoothRep.{0,u,v} ℂ (B.Levi F)) : Prop :=
  let hw := conjugatesLevi_reversePermutation F B
  IsLeviQuasicuspidal B.reverse J.representation ∧
    Nonempty ((transport B.reverse B B.reversePermutation hw J.representation).Equiv
      Y.representation)

/-- The bundled and unbundled field presentations use the same normalized
Jacquet functor. -/
theorem localFieldJacquetModels_eq {K : LocalFieldPackage.{u}} (T : K.TopologicalData)
    {n : ℕ} (B : BlockShape n) :
    AllFieldBZ.LocalFieldPackage.TopologicalData.normalizedJacquetFunctor.{u,v} T B =
      LocalFieldData.normalizedJacquetFunctor.{u,v} T B := rfl

/-- Agreement of the exact class maps of the two Jacquet presentations. -/
theorem localFieldJacquetClassModels_eq {K : LocalFieldPackage.{u}} (T : K.TopologicalData)
    {n : ℕ} (B : BlockShape n)
    (hL : letI := T.topology;
      PreservesFiniteLength (LocalFieldData.normalizedJacquetFunctor.{u,v} T B))
    (hE : letI := T.topology;
      PreservesFiniteLengthShortExact (LocalFieldData.normalizedJacquetFunctor.{u,v} T B)) :
    letI := T.topology
    map (T.normalizedJacquetFunctor B) hL hE =
      map (LocalFieldData.normalizedJacquetFunctor T B) hL hE := rfl

/-- The endpoint Jacquet reversal in the matrix functor presentation. -/
theorem matrixSegmentEndpointJacquetReversal {K : LocalFieldPackage.{u}} (T : K.TopologicalData)
    (hFull : SegmentFullJacquetStatement.{u,v} K T)
    (Δ : Segment.{v,u} T)
    (πZ πS : letI := T.topology;
      SmoothRep.{0,u,max u v} ℂ (GeneralLinear Δ.degree K.Carrier))
    (hZ : T.IsSegmentSocle Δ πZ) (hS : T.IsSegmentHead Δ πS) :
    letI := T.topology
    let B := BlockShape.uniform Δ.length Δ.rank Δ.rank_pos
    let J := (LocalFieldData.normalizedJacquetFunctor.{u,max u v} T B.reverse).obj πZ
    let Y := (LocalFieldData.normalizedJacquetFunctor.{u,max u v} T B).obj πS
    ReverseJacquetPair B J Y := by
  let := T.topology
  intro B J Y
  let J' := (T.normalizedJacquetFunctor B.reverse).obj πZ
  let Y' := (T.normalizedJacquetFunctor B).obj πS
  have hJ : J' = J :=
    congrArg (fun r => r.obj πZ) (localFieldJacquetModels_eq.{u,max u v} T B.reverse)
  have hY : Y' = Y :=
    congrArg (fun r => r.obj πS) (localFieldJacquetModels_eq.{u,max u v} T B)
  have hPair : ReverseJacquetPair B J' Y' :=
    segmentEndpointJacquetReversal.{u,v} T hFull Δ πZ πS hZ hS
  exact (congrArg₂ (ReverseJacquetPair B) hJ hY).mp hPair

end Langlands.Aubert.LocalFieldGraded
