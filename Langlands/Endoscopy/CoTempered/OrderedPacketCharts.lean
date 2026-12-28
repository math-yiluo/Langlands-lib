import Langlands.Endoscopy.CoTempered.OrderedAssembled
import Langlands.Endoscopy.CoTempered.OrderedFaithful
import Langlands.Endoscopy.CoTempered.OrderedPacketCosets
import Langlands.Endoscopy.CoTempered.OrderedPairTests

/-! # Packet charts from the two rational comparison models -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketCoordinates PacketTable.Transfers
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open LocalGroup.OrderedOrbits Aubert.General.RationalPointFamily OrderedSwap
open Aubert.Twisted ComponentEuler OrderedConnected OrderedPositions OrderedPacketPositions
open OrderedGeometryPair
universe t v k i g r o a l f b d s z
attribute [local instance] LocalGroup.identity_locallyCompactSpace LocalGroup.identityHaar_isHaarMeasure
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedPacketCharts

/-- Comparison results used in passing from the analytic data to the packet charts. -/
structure Lemmas : Prop where
  orbital : OrderedOrbitalStatement.{g,g}
  image : OrderedImageStatement.{t,v,k,i,g,max (g+1) r,o,a}
  lifting : OrderedLiftingStatement.{t,v,k,i,g,max (g+1) r,o,a}
  ordinary : OrdinaryInductionStatement.{g,max (g+1) r,g}
  connected : OrderedFaithful.Connected.{t,v,k,i,g,r,o,a,s}
  assembled : OrderedAssembledStatement.{t,v,k,i,g,r,o,a,s}
  positions : OrderedPacketPositionsStatement.{t,v,k,i,g,r,o,a,g,g,g,g,s,g}
  pair : OrderedPairTestsStatement.{t,v,k,i,g,r,o,a,l,f,b,d,s,z}
  tests : OrderedPairTests.Lemmas.{t,v,k,i,g,r,o,a,l,f,b,d,s,z}
  twists : OrderedTwistsStatement.{g,r}
  torus : OrderedTorusStatement.{g,r}
  cosets : OrderedCosetsStatement.{g,r}
  packet : OrderedPacketCosetsStatement.{t,v,k,i,g,r,o,a}

variable {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

/-- One signed complex and one extension system used throughout a row. -/
structure SignedModel (F : Type g) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {L : LocalGroup.{g}}
    (D : IndexTwo L.identity.toSubgroup) (M : L.AubertModels.{g,max (g+1) r}) where
  [nonarch : NonarchimedeanGroup L.identity.toSubgroup]
  E : RationalRealization F L.identity.toSubgroup
  C : D.TerminalData E.chart.Roots
  matchesFamily : E.Matches C.family
  Z : CenterRanks
  κ : Type
  [finite : Fintype κ]
  [order : LinearOrder κ]
  e : κ ≃ E.chart.Roots
  system : L.ExtensionSystem.{g,max (g+1) r} κ (extensionData C Z e)
  models : system.models = M

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K}
    {T : B.Transfers.{t,v,k,i,g,max (g+1) r,o,a}}
    {J : InfinitesimalData.{t,v,k,s} B.C} {x : Key K}
    (X : B.AubertRow J x) (p : B.Presentation x)
    (Y : B.AubertRow J p.residual) (q : B.Presentation X.swap.original) (R : T.Operators)
    (h : q.residual = Y.swap.original) (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ)

/-- On connected groups take opposite parabolics, detect the Levi dual,
and test the maps on single cosets only in the one-block case. -/
def Tests [NonarchimedeanGroup (B.group x).X] (E : RationalRealization F (B.group x).X) : Prop :=
  let e := OrderedImages.along (B := B)
    (B.unique ((B.group_eq X.swap.original).trans (B.group_eq x).symm))
  ∃ (P : E.OppositeParabolicData) (u : (B.group X.swap.original).X) (v : (B.group x).X),
    Matches (R.model q) e u P.M P.U ∧
    Matches (R.model p) (ContinuousMulEquiv.refl _) v P.M P.oppositeU ∧
    ∀ D : Position E e (R.model q) (R.model p), D.P = P → D.source.k = u → D.target.k = v →
      (∀ m : D.P.M, ((R.model q).lift (D.k (D.m m)) : (B.group X.swap.original).X) =
          u * e m * u⁻¹ ∧ ((R.model p).lift (D.m m) : (B.group x).X) = v * m.val * v⁻¹) →
      ∀ j : (B.packet q.residual).Occ,
        let y := (B.packet q.residual).toSupport j
        let c := (B.packet p.residual).toSupport (e₀ (residualEquiv X p Y q h j))
        let U := coefficient R q y
        let W := coefficient R p c
        OrderedPacketDual.Detects (D.P.realizeLevi D.m) (pull D.k U) W ∧
        (p.t = 1 → D.CosetTest U W (w := R.lift q q.flipAll.toWeyl)
          (w' := R.lift p p.flipAll.toWeyl) (R.op q q.flipAll y) (R.op p p.flipAll c)
          rationalAubertOppositeInduction)

/-- Use the signed chart at an outside row and a connected chart with the
prescribed packet duality elsewhere. -/
def Compare (M : B.Models) (I : Reflections.{t,v,k,i,g,max (g+1) r,o} B)
    (signed : ∀ w, SignedModel.{g,r} F (I x w) (M (B.P x).group)) : Prop :=
  (∃ w, let P := signed w
        letI := P.nonarch
        OrderedAssembled.Comparisons X p Y q R h e₀ (E := P.E) P.C P.Z) ∨
  (∃ (_ : NonarchimedeanGroup (B.group x).X)
     (E : RationalRealization F (B.group x).X) (hc : ∀ y, y ∈ (B.group x).identity),
    (E.packetModels.{g,r} hc).dual = (M (B.P x).group).dual ∧
    (p.t ≠ 1 → ∃ _ : NonarchimedeanGroup (B.group X.swap.original).X,
      Nonempty (R.model q).GenericModel) ∧ Tests X p Y q R h e₀ E)

variable {Λ : Type l} {S : StandardModules.{g,max (g+1) r,l} Λ}

/-- Data on the bounded table. All original-side conditions on a pair
refer to the particular presentation and assignment on that table. -/
structure Data (F : Type g) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (L : LocalSystem.{t,v,k,i,g,max (g+1) r,o,a} V) (G : Index (Quadratic V))
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max (g+1) r,o,s} (L.table G.extension) G.degree)
    (A : StarCommonField.{g,g,max (g+1) r,i,o,t,v,k,l} (L.table G.extension) S)
    (M : (L.table G.extension).Models)
    (I : Reflections.{t,v,k,i,g,max (g+1) r,o} (L.table G.extension)) where
  duality : U.J = (L.table G.extension).duality M
  cuts : ∀ x h co, ∀ s, ∃ Y : (L.transfer G.extension).OrderedCuts x s,
    Y.Inputs M ∧ Y.OriginalRows (U.source x h co).swap
  signed : ∀ x, x.G.degree ≤ G.degree → x.G.CoTempered x.ψ →
    ∀ w, SignedModel.{g,r} F (I x w) (M ((L.table G.extension).P x).group)
  operators : ∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
    Nonempty (OrderedLifts.Realization.{g,t,v,k,i,g,max (g+1) r,o,a,l,f,b,d,z}
      A (L.ops G.extension) p)
  pairs : ∀ (x : Key G.extension) (hx : InRange G x) (p : (L.table G.extension).Presentation x)
      (co : p.residual.G.CoTempered p.residual.ψ),
    let X := U.source x hx.bound hx.2
    let Y := U.source p.residual ((residualBound p).trans hx.bound) co
    ∀ (q : (L.table G.extension).Presentation X.swap.original) (ht : q.t = p.t)
      (h : q.residual = Y.swap.original),
      (∀ j, A.M.Swapped (p.gl (Fin.cast ht j)) (q.gl j)) →
      (∀ e₀, AssignedBy Y U.J e₀ → Compare X p Y q (L.ops G.extension) h e₀ M I
        (signed x hx.bound hx.2)) ∧
      (p.t = 1 → Nonempty (OrderedLifts.Realization.{g,t,v,k,i,g,max (g+1) r,o,a,l,f,b,d,z}
        A (L.ops G.extension) q))

end OrderedPacketCharts

/-- Construct the ordered charts of the component application on the
bounded system from geometric and analytic data over its local field. -/
def OrderedPacketChartsStatement : Prop :=
  OrderedPacketCharts.Lemmas.{t,v,k,i,g,r,o,a,l,f,b,d,s,z} →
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
      ∀ (M : (R.table G.extension).Models)
        (I : Reflections.{t,v,k,i,g,max (g+1) r,o} (R.table G.extension)),
        Nonempty (OrderedPacketCharts.Data.{t,v,k,i,g,r,o,a,l,f,b,d,s,z}
          A.P.F.Carrier R G U' F M I) →
        ChartData.{g,t,v,k,i,g,max (g+1) r,o,a,l,f,b,d,s,g,g,i,i,z} R G U' F M I

end Langlands.Endoscopy.CoTempered
