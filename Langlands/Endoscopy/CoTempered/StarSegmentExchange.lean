import Langlands.Endoscopy.CoTempered.StarSegmentOrbit

/-! # The exchange orbit in a segment Jacquet module -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open StarTableQuotient ClosedSemidirect
universe t v k i g r o w u

/-- In the source Levi only the residual radical is taken. Conjugation moves
its extracted GL factor to the outside and the full segment to the inside. -/
structure TableLevi.Exchange {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {G H R M : B.C.G} {n m : ℕ} (L : TableLevi B E G H n) (P : TableLevi B E G R m)
    (Q : TableLevi B E H M m) (N : TableLevi B E R M n) (w : (B.Y.group G).X) where
  orbit : L.SegmentOrbit P N w
  e : orbit.D ≃ₜ* Q.U
  radical : ∀ x : orbit.D, L.equiv x.val = (1,(e x).val)
  f : orbit.C →* Q.M
  residual : ∀ x : orbit.C, (L.equiv x.val).2 = (f x).val
  swap : ∀ x : orbit.I,
    StarProductJacquet.coordinates L.equiv.toMonoidHom f (orbit.c (orbit.d.projection x)) =
      N.segmentProjection Q (transportSubgroupEquiv P.equiv orbit.product x)

/-- This orbit gives the lower Jacquet contribution in the unprojected series. -/
def StarSegmentExchangeStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {E : Type u} [Field E] (F : LocalFieldData E),
    letI := F.topology
    letI := F.valuativeRel
    letI := F.localField
    ∀ {W : Type w} (D : TableJacquetData B E W) (ρ : W) {G H R M : B.C.G}
      [SigmaCompactSpace (B.Y.group G).X] {n : ℕ} (L : TableLevi B E G H n)
      (P : TableLevi B E G R (D.rank ρ)) (Q : TableLevi B E H M (D.rank ρ))
      (N : TableLevi B E R M n) {a : ℕ} (s : Geometric.OrderedDoubleCosets L.P P.P a)
      (S : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E)) (b : B.S.Irr H) (j : Fin a),
      L.InductionTopology → P.InductionTopology → N.InductionTopology →
      Jacquet.Localization.IsLimitOfCompactSubgroups L.U →
      Jacquet.Localization.IsLimitOfCompactSubgroups P.U →
      Jacquet.Localization.IsLimitOfCompactSubgroups Q.U →
      D.levi H (D.rank ρ) M = some Q → D.levi R n M = some N →
      (jacquet Q ((B.Y.group H).model b)).IsAdmissible → (∃ jac, D.Actual jac) →
      L.Exchange P Q N (s.representative j) →
      TableJacquetData.SegmentImage.{t,v,k,i,g,max u r,o,w,u} D ρ P b S
        ((TableLevi.segmentSeries.{t,v,k,i,g,max u r,o,u} L P s S b).gradedRepresentation j)

end Langlands.Endoscopy.CoTempered
