import Langlands.Endoscopy.CoTempered.OrderedComparison
import Langlands.Endoscopy.CoTempered.OrderedConnected
import Langlands.Endoscopy.CoTempered.OrderedDescent

/-! # Ordered comparisons from the rational and signed models -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketCoordinates PacketTable.Transfers
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open LocalGroup.OrderedOrbits Aubert.General.RationalPointFamily OrderedSwap

universe t v k i g r o a l f b d s z

namespace OrderedAnalysis
set_option maxHeartbeats 3800000

/-- Comparison and transfer results used on the same system of representations. -/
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
  connected : CoTempered.OrderedConnectedStatement.{t,v,k,i,g,r,o,a,s}
  involutive : RationalAubertFunctorInvolutivityStatement.{g,r}
  opposite : RationalAubertOppositeInductionStatement.{g,r}

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K}
    {T : B.Transfers.{t,v,k,i,g,max (g+1) r,o,a}}
    {Λ : Type l} {S : StandardModules.{g,max (g+1) r,l} Λ}

/-- Compare a pair of inductions using the assigned residual labels. The
connected comparison is over the field of the operator realization. -/
def Compare {J : InfinitesimalData.{t,v,k,s} B.C} {x : Key K}
    (A : StarCommonField.{g,g,max (g+1) r,i,o,t,v,k,l} B S)
    (M : B.Models) (I : Reflections.{t,v,k,i,g,max (g+1) r,o} B)
    (X : B.AubertRow J x) (p : B.Presentation x)
    (Y : B.AubertRow J p.residual) (q : B.Presentation X.swap.original) (R : T.Operators)
    (h : q.residual = Y.swap.original) (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ)
    (ho : RationalAubertOppositeInductionStatement.{g,r}) : Prop :=
  (∃ h' : Outer.{t,v,k,i,g,max (g+1) r,o} B x, ∃ ι : Type g,
    OrderedDescent.Comparisons.{t,v,k,i,g,max (g+1) r,o,g,a,s,g}
      X p Y q R h e₀ (I x h') (M (B.P x).group) ι) ∨
  (let H := A.P.F.canonicalTopologicalData
   letI := H.topology
   letI := H.valuativeRel
   letI := H.localField
   ∃ (_ : NonarchimedeanGroup (B.group x).X)
     (E : RationalRealization A.P.F.Carrier (B.group x).X)
     (hc : ∀ y, y ∈ (B.group x).identity),
     (E.packetModels.{g,r} hc).dual = (M (B.P x).group).dual ∧
       OrderedConnected.Comparisons X p Y q R h e₀ E ho)

/-- Local data before computing the normalization of the original
reflection, the determinant partners and the images of the inductions. -/
structure Data (L : LocalSystem.{t,v,k,i,g,max (g+1) r,o,a} V) (G : Index (Quadratic V))
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max (g+1) r,o,s} (L.table G.extension) G.degree)
    (A : StarCommonField.{g,g,max (g+1) r,i,o,t,v,k,l} (L.table G.extension) S)
    (M : (L.table G.extension).Models)
      (I : Reflections.{t,v,k,i,g,max (g+1) r,o} (L.table G.extension))
    (ho : RationalAubertOppositeInductionStatement.{g,r}) : Prop where
  duality : U.J = (L.table G.extension).duality M
  cuts : ∀ x h co, ∀ s, ∃ Y : (L.transfer G.extension).OrderedCuts x s,
    Y.Inputs M ∧ Y.OriginalRows (U.source x h co).swap
  terminal : ∀ x h co (h' : Outer.{t,v,k,i,g,max (g+1) r,o} (L.table G.extension) x),
    ((L.table G.extension).group x).haar.Regular ∧
      OrderedTerminal.Terms.{t,v,k,i,g,max (g+1) r,o,g} (U.source x h co).swap
        (I x h') (M ((L.table G.extension).P x).group)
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
      (∀ e₀, AssignedBy Y U.J e₀ → Compare A M I X p Y q (L.ops G.extension) h e₀ ho) ∧
      (p.t = 1 → Nonempty (OrderedLifts.Realization.{g,t,v,k,i,g,max (g+1) r,o,a,l,f,b,d,z}
        A (L.ops G.extension) q))

end OrderedAnalysis

set_option maxHeartbeats 4200000 in
/-- Derive the ordered comparisons, including the original one-block
normalization from tempered residual transfer and the signed action. -/
def OrderedAnalysisStatement : Prop :=
  ∀ (D : OrderedAnalysis.Lemmas.{t,v,k,i,g,r,o,a,l,f,b,d,s,z})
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
      OrderedAnalysis.Data.{t,v,k,i,g,r,o,a,l,f,b,d,s,z} L G U A M I D.opposite →
      ChartAnalysisData.{g,t,v,k,i,g,max (g+1) r,o,a,l,f,b,d,s,g,g,z} L G U A M I

end Langlands.Endoscopy.CoTempered
