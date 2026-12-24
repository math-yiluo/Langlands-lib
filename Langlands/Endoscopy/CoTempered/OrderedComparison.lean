import Langlands.Endoscopy.CoTempered.StarPowerApplication
import Langlands.Endoscopy.CoTempered.StarComponentInputs
import Langlands.Endoscopy.CoTempered.ComponentOrderedFibers
import Langlands.Endoscopy.CoTempered.OrderedLifts

/-! # The ordered charts on the bounded system from generating representatives -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketCoordinates Tempered GenericIntertwining
open Langlands.Aubert.Twisted Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open PacketTable.Transfers NonabelianSystem.DeligneHenniart SimultaneousTransfer LocalGroup.OrderedOrbits
open ECR Packet.BlockProjection Langlands.VirtualRepresentation.Weil
open scoped Classical

universe u t v k i g r o a l f b d₁ s z₃ j z₅
namespace OrderedSwap
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}

set_option maxHeartbeats 3200000 in
/-- Analytic data on the system of the charts. At each representative use
one set of cuts for descent and for comparison with the original rows. -/
structure ChartAnalysisData (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V))
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
    (M : (L.table G.extension).Models) (I : Reflections (L.table G.extension)) : Prop where
  duality : U.J = (L.table G.extension).duality M
  cuts : ∀ x h co, ∀ s, ∃ Y : (L.transfer G.extension).OrderedCuts x s,
    Y.Inputs M ∧ Y.OriginalRows (U.source x h co).swap
  terminal : ∀ x h co (ho : Outer (L.table G.extension) x),
    let X := (U.source x h co).swap
    ∀ (d : (L.table G.extension).S.DetTwist ((L.table G.extension).P X.original).group)
      (b c : X.old.Occ), ((L.table G.extension).packet X.original).label c =
        d.twist (((L.table G.extension).packet X.original).label b) →
      TerminalDeterminant.Pair.{g,r,j} (I x ho) (M ((L.table G.extension).P x).group)
        (X.old.label b) (X.old.label c)
  operators : ∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
    Nonempty (OrderedLifts.Realization.{u,t,v,k,i,g,r,o,a,l,f,b,d₁,z₅} A (L.ops G.extension) p)
  pairs : ∀ (x : Key G.extension) (hx : InRange G x) (p : (L.table G.extension).Presentation x)
      (co : p.residual.G.CoTempered p.residual.ψ),
    let X := U.source x hx.bound hx.2
    let Y := U.source p.residual ((residualBound p).trans hx.bound) co
    ∀ (q : (L.table G.extension).Presentation X.swap.original) (ht : q.t = p.t)
      (h : q.residual = Y.swap.original),
      (∀ j, A.M.Swapped (p.gl (Fin.cast ht j)) (q.gl j)) →
      MatchedInductions.{t,v,k,i,g,r,o,a,s,z₃} X U.J p Y q (L.ops G.extension) h ∧
      (p.t = 1 → Nonempty (OrderedLifts.Realization.{u,t,v,k,i,g,r,o,a,l,f,b,d₁,z₅} A (L.ops G.extension) q))

end OrderedSwap

set_option maxHeartbeats 4500000 in
/-- Use the uncut determinant action and field choices, together with the
specified lifts on both sides of the comparison, on the same bounded family. -/
def OrderedComparisonStatement : Prop :=
  StarComponentInputsStatement.{t,v,k,i,g,max g r,o,a} →
  FieldExchangeStatement.{u,t,v,k,i,g,max g r,o} →
  ComponentOrderedFibersStatement.{t,v,k,i,g,r,o,a} →
  OrderedLiftsStatement.{u,t,v,k,i,g,r,o,a,l,f,b,d₁,z₅} →
  OrderedOrbitalStatement.{g,u} → Transfer.OrbitalStatement.{u} → Transfer.MatchingStatement.{u} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V)),
    L.PacketInput G → L.ComponentTemperedInput G → StarTablePairings L G →
    (∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
      (L.table G.extension).EvenAction x) →
    ∀ {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
      (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
      (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree),
      StarRowModels (L := L) (G := G) U A → (L.table G.extension).CommonTwist A.M.rep →
      (∀ (x : Key G.extension), x.G.degree ≤ G.degree → x.G.CoTempered x.ψ →
        (L.transfer G.extension).WeilChoices A.M.rep x.G) →
      let R := StarBounded.cut G.degree L
      let F := StarBounded.field G.degree A
      let U' := StarBounded.family U
      ∀ (M : (R.table G.extension).Models) (I : OrderedSwap.Reflections (R.table G.extension)),
        OrderedSwap.ChartAnalysisData.{u,t,v,k,i,g,r,o,a,l,f,b,d₁,s,z₃,j,z₅} R G U' F M I →
        OrderedSwap.ChartData.{u,t,v,k,i,g,r,o,a,l,f,b,d₁,s,z₃,j,i,i,z₅} R G U' F M I

end Langlands.Endoscopy.CoTempered
