import Langlands.Endoscopy.CoTempered.OrderedAnalysis
import Langlands.Endoscopy.CoTempered.OrderedCutModels

/-! # Ordered packet charts on the bounded table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketCoordinates PacketTable.Transfers
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open LocalGroup.OrderedOrbits Aubert.General.RationalPointFamily OrderedSwap

universe t v k i g r o a l f b d s z

namespace OrderedBounded
set_option maxHeartbeats 4000000

structure Lemmas : Prop where
  localData : OrderedAnalysis.Lemmas.{t,v,k,i,g,r,o,a,l,f,b,d,s,z}
  criteria : OrderedCriteria.{t,v,k,i,g,max (g+1) r,o,a}
  signs : OrderedPacketSignsStatement.{t,v,k,i,g,max (g+1) r,o,a}
  connected : Classification.OrderedConnectedStatement.{t,v,k,i,g,r,o}
  matching : PacketTable.Transfers.OrderedMatchingStatement.{t,v,k,i,g,max (g+1) r,o,a,g,z}
  chart : OrderedChartStatement.{t,v,k,i,g,max (g+1) r,o,a,g,z}
  cuts : OrderedCutModelsStatement.{t,v,k,i,g,r,o,a,z}
  analysis : OrderedAnalysisStatement.{t,v,k,i,g,r,o,a,l,f,b,d,s,z}
  cut : StarComponentInputsStatement.{t,v,k,i,g,max (g+1) r,o,a}
  family : StarBoundedFamilyStatement.{g,max (g+1) r,i,o,t,v,k,s}
  exchange : FieldExchangeStatement.{g,t,v,k,i,g,max (g+1) r,o}
  fibers : ComponentOrderedFibersStatement.{t,v,k,i,g,max (g+1) r,o,a}
  comparison : OrderedComparisonStatement.{g,t,v,k,i,g,max (g+1) r,o,a,l,f,b,d,s,g,g,z}

variable {V : Type t} [Group V] [TopologicalSpace V]
    {Λ : Type l} {S : StandardModules.{g,max (g+1) r,l} Λ}

/-- Extend the parabolic inputs beyond the induction range just for the
identity parabolic on rows with an outside component. -/
def Needed (G : Index (Quadratic V)) {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K} {x : Key K} (p : B.Presentation x) : Prop :=
  InRange G x ∨ (Outer.{t,v,k,i,g,max (g+1) r,o} B x ∧ p.t = 0)

/-- The hypotheses on the restricted table. The two operator realizations
use the field of the swap. The identity parabolic is included in the same
comparison as the other parabolics. -/
structure Data (L : LocalSystem.{t,v,k,i,g,max (g+1) r,o,a} V) (G : Index (Quadratic V))
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max (g+1) r,o,s} (L.table G.extension) G.degree)
    (A : StarCommonField.{g,g,max (g+1) r,i,o,t,v,k,l} (L.table G.extension) S)
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (T : (L.table G.extension).Operators.{t,v,k,i,g,r,o,g} F)
    (I : Reflections.{t,v,k,i,g,max (g+1) r,o} (L.table G.extension))
    (ho : RationalAubertOppositeInductionStatement.{g,r}) : Prop where
  duality : U.J = (L.table G.extension).duality T.models
  catalog : ∀ e : G.extension = none,
    Nonempty (e ▸ L.table G.extension : PacketTable (W := V) none).OrdinaryCatalog
  cuts : ∀ x h co, ∀ s, ∃ Y : (L.transfer G.extension).OrderedCuts x s,
    OrderedCutModels.Geometry.{t,v,k,i,g,r,o,a,z} T Y ∧
      OrderedCutModels.Common F Y (U.source x h co).swap
  operators : ∀ (x : Key G.extension), x.G.degree ≤ G.degree → x.G.CoTempered x.ψ →
    ∀ p : (L.table G.extension).Presentation x, Needed.{t,v,k,i,g,r,o} G p →
    Nonempty (OrderedLifts.Realization.{g,t,v,k,i,g,max (g+1) r,o,a,l,f,b,d,z}
      A (L.ops G.extension) p)
  pairs : ∀ (x : Key G.extension) (hx : x.G.degree ≤ G.degree) (c : x.G.CoTempered x.ψ)
      (p : (L.table G.extension).Presentation x), Needed.{t,v,k,i,g,r,o} G p →
      ∀ (co : p.residual.G.CoTempered p.residual.ψ),
    let X := U.source x hx c
    let Y := U.source p.residual ((residualBound p).trans hx) co
    ∀ (q : (L.table G.extension).Presentation X.swap.original) (ht : q.t = p.t)
      (h : q.residual = Y.swap.original),
      (∀ j, A.M.Swapped (p.gl (Fin.cast ht j)) (q.gl j)) →
      (∀ e₀, AssignedBy Y U.J e₀ →
        OrderedAnalysis.Compare A T.models I X p Y q (L.ops G.extension) h e₀ ho) ∧
      (p.t = 1 → Nonempty (OrderedLifts.Realization.{g,t,v,k,i,g,max (g+1) r,o,a,l,f,b,d,z}
        A (L.ops G.extension) q))

end OrderedBounded

set_option maxHeartbeats 4700000 in
/-- Supply the chart input of the component application on the actual
restriction, using the packet hypotheses and assignment before restriction. -/
def OrderedBoundedStatement : Prop :=
  ∀ (D : OrderedBounded.Lemmas.{t,v,k,i,g,r,o,a,l,f,b,d,s,z})
    {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max (g+1) r,o,a} V) (G : Index (Quadratic V)),
    L.PacketInput G → L.ComponentTemperedInput G → StarTablePairings L G →
    (L.table G.extension).TrivialEndpoint →
    (∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
      (L.table G.extension).EvenAction x) →
    ∀ {Λ : Type l} {S : StandardModules.{g,max (g+1) r,l} Λ}
      (A : StarCommonField.{g,g,max (g+1) r,i,o,t,v,k,l} (L.table G.extension) S)
      (U : PacketTable.AubertFamily.{t,v,k,i,g,max (g+1) r,o,s} (L.table G.extension) G.degree),
      StarRowModels.{g,g,max (g+1) r,i,o,t,v,k,a,l,s} (L := L) (G := G) U A → (L.table G.extension).CommonTwist A.M.rep →
      (∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.CoTempered x.ψ →
        (L.transfer G.extension).WeilChoices A.M.rep x.G) →
      let R := StarBounded.cut G.degree L
      let F := StarBounded.field G.degree A
      let U' := StarBounded.family U
      let H := A.P.F.canonicalTopologicalData
      letI := H.topology
      letI := H.valuativeRel
      letI := H.localField
      ∀ (T : (R.table G.extension).Operators.{t,v,k,i,g,r,o,g} A.P.F.Carrier)
        (I : Reflections.{t,v,k,i,g,max (g+1) r,o} (R.table G.extension)),
        OrderedBounded.Data.{t,v,k,i,g,r,o,a,l,f,b,d,s,z} R G U' F T I D.localData.opposite →
        ChartData.{g,t,v,k,i,g,max (g+1) r,o,a,l,f,b,d,s,g,g,i,i,z} R G U' F T.models I

end Langlands.Endoscopy.CoTempered
