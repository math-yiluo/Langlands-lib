import Langlands.Endoscopy.CoTempered.OrderedBounded
import Langlands.Representation.Aubert.General.RationalAubertOppositeInductionProof

/-! # Ordered comparisons using the faithful rational action -/


noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketCoordinates PacketTable.Transfers
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open LocalGroup.OrderedOrbits Aubert.General.RationalPointFamily OrderedSwap

universe t v k i g r o a l f b d s z
namespace OrderedFaithful
set_option maxHeartbeats 4700000

/-- Connected specialization with the proved opposite-induction comparison. -/
def Connected : Prop :=
  OrdinaryInductionStatement.{g,max (g+1) r,g} →
  ∀ {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K}
    {T : B.Transfers.{t,v,k,i,g,max (g+1) r,o,a}}
    {I : InfinitesimalData.{t,v,k,s} B.C} {x : Key K}
    (X : B.AubertRow I x) (J : B.Duality) (p : B.Presentation x)
    (Y : B.AubertRow I p.residual) (q : B.Presentation X.swap.original) (R : T.Operators)
    (h : q.residual = Y.swap.original) (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ)
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [NonarchimedeanGroup (B.group x).X] (E : RationalRealization F (B.group x).X)
    (hc : ∀ z, z ∈ (B.group x).identity),
    (E.packetModels.{g,r} hc).dual = J.dual (B.P x).group →
    (∀ b, (B.packet p.residual).label (e₀ b) = (Y.packet J).label b) →
    (p.t = 1 → PacketCoordinates.Normalized R q) →
    OrderedConnected.Comparisons X p Y q R h e₀ E rationalAubertOppositeInduction →
    MatchedInductions.{t,v,k,i,g,max (g+1) r,o,a,s,g} X J p Y q R h

/-- The ordered analysis inputs independent of the connected specialization. -/
structure Lemmas : Prop where
  lifts : OrderedLiftsStatement.{g,t,v,k,i,g,max (g+1) r,o,a,l,f,b,d,z}
  orbital : OrderedOrbitalStatement.{g,g}
  transfer : Transfer.OrbitalStatement.{g}
  matching : Transfer.MatchingStatement.{g}
  normalization : OrderedNormalizationStatement.{g,t,v,k,i,g,max (g+1) r,o,a,l,f,b,d,z}
  image : OrderedImageStatement.{t,v,k,i,g,max (g+1) r,o,a}
  lifting : OrderedLiftingStatement.{t,v,k,i,g,max (g+1) r,o,a}
  levi : OrderedLeviStatement.{g,t,v,k,i,g,max (g+1) r,o,a,l,f,b,d,s,g}
  terminal : OrderedTerminalStatement.{t,v,k,i,g,max (g+1) r,o,g}
  images : OrderedImagesStatement.{t,v,k,i,g,max (g+1) r,o,g,a,s}
  descent : CoTempered.OrderedDescentStatement.{t,v,k,i,g,max (g+1) r,o,g,a,s,g}
  ordinary : OrdinaryInductionStatement.{g,max (g+1) r,g}

/-- Produce the same chart analysis on the full local system. -/
def Analysis : Prop :=
  ∀ (_D : Lemmas.{t,v,k,i,g,r,o,a,l,f,b,d,s,z})
    {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max (g+1) r,o,a} V) (G : Index (Quadratic V)),
    L.PacketInput G → L.ComponentTemperedInput G → (L.table G.extension).TrivialEndpoint →
    (∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
      (L.table G.extension).EvenAction x) →
    ∀ {Λ : Type l} {S : StandardModules.{g,max (g+1) r,l} Λ}
      (A : StarCommonField.{g,g,max (g+1) r,i,o,t,v,k,l} (L.table G.extension) S)
      (U : PacketTable.AubertFamily.{t,v,k,i,g,max (g+1) r,o,s} (L.table G.extension) G.degree),
      U.Assigned → ∀ (M : (L.table G.extension).Models)
      (I : Reflections.{t,v,k,i,g,max (g+1) r,o} (L.table G.extension)),
      OrderedAnalysis.Data.{t,v,k,i,g,r,o,a,l,f,b,d,s,z} L G U A M I rationalAubertOppositeInduction →
      ChartAnalysisData.{g,t,v,k,i,g,max (g+1) r,o,a,l,f,b,d,s,g,g,z} L G U A M I

/-- Additional lemmas for restricting the charts to the degree bound. -/
structure BoundedLemmas : Prop where
  localData : Lemmas.{t,v,k,i,g,r,o,a,l,f,b,d,s,z}
  criteria : OrderedCriteria.{t,v,k,i,g,max (g+1) r,o,a}
  signs : OrderedPacketSignsStatement.{t,v,k,i,g,max (g+1) r,o,a}
  connected : Classification.OrderedConnectedStatement.{t,v,k,i,g,r,o}
  matching : PacketTable.Transfers.OrderedMatchingStatement.{t,v,k,i,g,max (g+1) r,o,a,g,z}
  chart : OrderedChartStatement.{t,v,k,i,g,max (g+1) r,o,a,g,z}
  cuts : OrderedCutModelsStatement.{t,v,k,i,g,r,o,a,z}
  cut : StarComponentInputsStatement.{t,v,k,i,g,max (g+1) r,o,a}
  family : StarBoundedFamilyStatement.{g,max (g+1) r,i,o,t,v,k,s}
  exchange : FieldExchangeStatement.{g,t,v,k,i,g,max (g+1) r,o}
  fibers : ComponentOrderedFibersStatement.{t,v,k,i,g,max (g+1) r,o,a}
  comparison : OrderedComparisonStatement.{g,t,v,k,i,g,max (g+1) r,o,a,l,f,b,d,s,g,g,z}

/-- Supply the component application with the bounded charts. -/
def Bounded : Prop :=
  ∀ (_D : BoundedLemmas.{t,v,k,i,g,r,o,a,l,f,b,d,s,z})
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
        OrderedBounded.Data.{t,v,k,i,g,r,o,a,l,f,b,d,s,z} R G U' F T I rationalAubertOppositeInduction →
        ChartData.{g,t,v,k,i,g,max (g+1) r,o,a,l,f,b,d,s,g,g,i,i,z} R G U' F T.models I

end OrderedFaithful

/-- The connected comparison and its two applications require no natural
isomorphism between the square of the Aubert functor and the identity. -/
def OrderedFaithfulStatement : Prop :=
  OrderedFaithful.Connected.{t,v,k,i,g,r,o,a,s} ∧
  OrderedFaithful.Analysis.{t,v,k,i,g,r,o,a,l,f,b,d,s,z} ∧
  OrderedFaithful.Bounded.{t,v,k,i,g,r,o,a,l,f,b,d,s,z}

end Langlands.Endoscopy.CoTempered
