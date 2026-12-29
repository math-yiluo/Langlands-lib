import Langlands.Endoscopy.CoTempered.OrderedPacketCharts
import Langlands.Endoscopy.CoTempered.OrderedSignedPositions
import Langlands.Endoscopy.CoTempered.OrderedRowCharts
import Langlands.Endoscopy.CoTempered.StarFieldProof

/-! # Packet and operator charts from a common system of rows -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates PacketTable.Transfers
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open LocalGroup.OrderedOrbits Aubert.General.RationalPointFamily OrderedSwap
open Aubert.Twisted ComponentEuler OrderedProduct OrderedCycles Tempered OrderedRowCharts
open scoped Classical
universe t v k i g r o a l f b d s z
attribute [local instance] LocalGroup.identity_locallyCompactSpace
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedRowApplication

structure Lemmas : Prop where
  packet : OrderedPacketChartsStatement.{t,v,k,i,g,r,o,a,l,f,b,d,s,z}
  charts : OrderedPacketCharts.Lemmas.{t,v,k,i,g,r,o,a,l,f,b,d,s,z}
  rows : OrderedRowChartsStatement.{t,v,k,i,g,r,o,a,z}
  descent : OrderedRowCharts.Lemmas.{t,v,k,i,g,r,o,a,z}
  signed : OrderedSignedPositionsStatement.{t,v,k,i,g,r,o,a,s}
  support : OrderedSupportPiecesStatement.{g,r}
  action : OrderedSupportActionStatement.{g,r}
  parts : OrderedPartsStatement.{g,max (g+1) r,g}

variable {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K}
    {D : B.Transfers.{t,v,k,i,g,max (g+1) r,o,a}} {x : Key K}
    {Λ : Type l} {S : StandardModules.{g,max (g+1) r,l} Λ}

/-- One choice of signed representatives and Levi sources. Each cycle
identity uses the residual view fixed by the row system. -/
structure Model (A : StarCommonField.{g,g,max (g+1) r,i,o,t,v,k,l} B S)
    (R : D.Operators) (p : B.Presentation x) {n : ℕ}
    (H : Rows.{t,v,k,i,g,r,o,a,z} F D n) (hr : p.residual.G.degree ≤ n)
    (kind : p.residual.G.CoTempered p.residual.ψ ∨ p.residual.G.Tempered p.residual.ψ) where
  unpaired : ∃ na : NonarchimedeanGroup (B.group x).X,
    letI := na
    ∀ c : p.Class, ∃ (Z : R.GenericRealization p c)
      (J : ArthurOperatorData.{g,max (g+1) r,g,f,b,0} (Z.model.rep (R.linear.inducing p c))
        Z.lift Z.scalar Z.family),
      HEq J.lifts.F A.P.F ∧ HEq J.lifts.E (baseExtension A.P.F) ∧ HEq J.lifts.ψ A.ψF
  θ : ∀ b, MulAut (R.linear.points b)
  sources : R.linear.Sources p θ
  factors : R.LeviFactors p
  generators : OrderedLifts.Generators.{t,v,k,i,g,max (g+1) r,o,a} R p θ
  normalize : ∀ s w c (hc : Cycles w c),
    ∃ J : OrderedCycles.Row.{t,v,k,i,g,max (g+1) r,o,a,d} R sources c,
    OrderedExtension.Normalized.{g,t,v,k,i,g,max (g+1) r,o,a,d}
      factors (H p.residual hr kind s).chart hc J

variable {J : InfinitesimalData.{t,v,k,s} B.C}
    (X : B.AubertRow J x) (p : B.Presentation x)
    (Y : B.AubertRow J p.residual) (q : B.Presentation X.swap.original) (R : D.Operators)
    (h : q.residual = Y.swap.original) (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ)

/-- Use the group chart of the chosen operator models at a connected key.
At the trivial orthogonal endpoint only the chart needs to be specified. -/
def Positions (T : B.Operators.{t,v,k,i,g,r,o,g} F)
    (I : Reflections.{t,v,k,i,g,max (g+1) r,o} B)
    (signed : ∀ w, OrderedPacketCharts.SignedModel.{g,r} F (I x w) (T.models (B.P x).group)) :
    Prop :=
  (∃ w, let P := signed w
        letI := P.nonarch
        ∀ _ : NonarchimedeanGroup (B.group x).X,
          OrderedSignedPositions.Paired X p Y q R h e₀ P.matchesFamily P.Z) ∨
  ((p.t ≠ 1 → ∃ _ : NonarchimedeanGroup (B.group X.swap.original).X,
      Nonempty (R.model q).GenericModel) ∧
    ∀ _ : NonarchimedeanGroup (B.group x).X,
      (∃ hn : B.C.kind (B.P x).group ≠ .evenO,
        OrderedPacketCharts.Tests X p Y q R h e₀
          (F := F) ⟨T.chart _ hn, T.equiv _ hn⟩) ∨
      (x.G = Index.splitEven 0 ∧ ∃ E : RationalRealization F (B.group x).X,
        OrderedPacketCharts.Tests X p Y q R h e₀ E))

/-- All normalization tests and the ordered cuts use the same views of
the bounded table. -/
structure Data (F : Type g) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (L : LocalSystem.{t,v,k,i,g,max (g+1) r,o,a} V) (G : Index (Quadratic V))
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max (g+1) r,o,s} (L.table G.extension) G.degree)
    (A : StarCommonField.{g,g,max (g+1) r,i,o,t,v,k,l} (L.table G.extension) S)
    (T : (L.table G.extension).Operators.{t,v,k,i,g,r,o,g} F)
    (I : Reflections.{t,v,k,i,g,max (g+1) r,o} (L.table G.extension)) where
  duality : U.J = (L.table G.extension).duality T.models
  catalog : ∀ e : G.extension = none,
    Nonempty (e ▸ L.table G.extension : PacketTable (W := V) none).OrdinaryCatalog
  rows : Rows.{t,v,k,i,g,r,o,a,z} F (L.transfer G.extension) G.degree
  descent : ∀ x h co s, OrderedRowCharts.Descent T rows x h co s (U.source x h co).swap
  signed : ∀ x, x.G.degree ≤ G.degree → x.G.CoTempered x.ψ → ∀ w,
    OrderedPacketCharts.SignedModel.{g,r} F (I x w) (T.models ((L.table G.extension).P x).group)
  operators : ∀ (x : Key G.extension) (hx : InRange G x) (p : (L.table G.extension).Presentation x),
    Nonempty (Model.{t,v,k,i,g,r,o,a,l,f,b,d,z} A (L.ops G.extension) p rows
      ((residualBound p).trans hx.bound)
      (.inl (StarFieldModels.residual_co A.M.models p (L.presents _ _) (L.presents _ _) hx.2)))
  pairs : ∀ (x : Key G.extension) (hx : InRange G x) (p : (L.table G.extension).Presentation x)
      (co : p.residual.G.CoTempered p.residual.ψ),
    let X := U.source x hx.bound hx.2
    let Y := U.source p.residual ((residualBound p).trans hx.bound) co
    ∀ (q : (L.table G.extension).Presentation X.swap.original) (ht : q.t = p.t)
      (h : q.residual = Y.swap.original),
      (∀ j, A.M.Swapped (p.gl (Fin.cast ht j)) (q.gl j)) →
      (∀ e₀, AssignedBy Y U.J e₀ → Positions X p Y q (L.ops G.extension) h e₀ T I
        (signed x hx.bound hx.2)) ∧
      (p.t = 1 → Nonempty (Model.{t,v,k,i,g,r,o,a,l,f,b,d,z} A (L.ops G.extension) q rows
        ((residualBound q).trans hx.bound) (.inr (by rw [h]; exact Y.swap.tempered))))

end OrderedRowApplication

/-- The full chart data for the component application from the same
operator models and product matching charts on both sides. -/
def OrderedRowApplicationStatement : Prop :=
  OrderedRowApplication.Lemmas.{t,v,k,i,g,r,o,a,l,f,b,d,s,z} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max (g+1) r,o,a} V) (G : Index (Quadratic V)),
    L.PacketInput G → L.ComponentTemperedInput G → StarTablePairings L G →
    (L.table G.extension).TrivialEndpoint →
    (∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
      (L.table G.extension).EvenAction x) →
    ∀ {Λ : Type l} {S : StandardModules.{g,max (g+1) r,l} Λ}
      (A : StarCommonField.{g,g,max (g+1) r,i,o,t,v,k,l} (L.table G.extension) S)
      (U : PacketTable.AubertFamily.{t,v,k,i,g,max (g+1) r,o,s} (L.table G.extension) G.degree),
      StarRowModels.{g,g,max (g+1) r,i,o,t,v,k,a,l,s} (L := L) (G := G) U A →
      (L.table G.extension).CommonTwist A.M.rep →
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
        Nonempty (OrderedRowApplication.Data.{t,v,k,i,g,r,o,a,l,f,b,d,s,z}
          A.P.F.Carrier R G U' F T I) →
        ChartData.{g,t,v,k,i,g,max (g+1) r,o,a,l,f,b,d,s,g,g,i,i,z} R G U' F T.models I

end Langlands.Endoscopy.CoTempered
