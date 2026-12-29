import Langlands.Endoscopy.CoTempered.OrderedRowApplication
import Langlands.Endoscopy.CoTempered.StarDirectApplication
import Langlands.Endoscopy.Classification.TensorRange

/-! # The scalar relation on the original system from common ordered rows -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketCoordinates Tempered
open PacketTable.Transfers LocalGroup.OrderedOrbits OrderedSwap
open scoped Classical

universe g r i o w t v k a l s e₁ h z₂ j₃ d m₁ n₁ b₁ v₁ v₂ f b d₁ f₁ q₁ j₂ z₁ s₂ s₃ z₄ z

set_option maxHeartbeats 6500000 in
/-- At the co-tempered step of degree induction, use one common system of
ordered rows on the bounded packet table for both the cut comparisons and
the operators. The three conclusions concern the original local system. -/
def OrderedScalarApplicationStatement : Prop :=
  OrderedAubertStatement.{t,v,k,i,g,max (g+1) r,o,a,s} →
  OrderedCriteria.{t,v,k,i,g,max (g+1) r,o,a} →
  Classification.OrderedConnectedStatement.{t,v,k,i,g,r,o} →
  OrderedOrbitalStatement.{g,g} →
  PacketTable.Transfers.OrderedMatchingStatement.{t,v,k,i,g,max (g+1) r,o,a,g,z} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max (g+1) r,o,a} V) (C : Comparisons V)
    (G : Index (Quadratic V)),
    (L.componentClaims C).Below G → L.ComponentEarly C G → StarTablePairings L G →
    (L.table G.extension).TrivialEndpoint →
    (∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
      (L.table G.extension).EvenAction x) →
    (L.table G.extension).OrdinaryDeterminants →
    ∀ {Λ : Type l} {S : StandardModules.{g,max (g+1) r,l} Λ}
      (A : StarCommonField.{g,g,max (g+1) r,i,o,t,v,k,l} (L.table G.extension) S)
      (U : PacketTable.AubertFamily.{t,v,k,i,g,max (g+1) r,o,s} (L.table G.extension) G.degree)
      (rows : StarRowModels.{g,g,max (g+1) r,i,o,t,v,k,a,l,s} (L := L) (G := G) U A),
    (L.table G.extension).TensorCatalog A.M.rep →
    (L.table G.extension).CommonTwist A.M.rep →
    (∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.CoTempered x.ψ →
      (L.transfer G.extension).WeilChoices A.M.rep x.G) →
    U.Star → U.Virtual → StarSpectral.InRange (L.transfer G.extension) G.degree →
    ∀ (W : Type w) [DecidableEq W], Nonempty (W ≃ A.P.Label) →
    let R := StarBounded.cut G.degree L
    let F := StarBounded.field G.degree A
    let U' := StarBounded.family U
    let B := StarBounded.coordinates G.degree rows.coordinates
    let H := A.P.F.canonicalTopologicalData
    letI := H.topology
    letI := H.valuativeRel
    letI := H.localField
    ∀ (T : (R.table G.extension).Operators.{t,v,k,i,g,r,o,g} A.P.F.Carrier)
      (I : Reflections.{t,v,k,i,g,max (g+1) r,o} (R.table G.extension)),
    Nonempty (OrderedRowApplication.Data.{t,v,k,i,g,r,o,a,l,f,b,d₁,s,z}
      A.P.F.Carrier R G U' F T I) →
    ∀ (Y : B.Charts (R.ops G.extension) G),
    ChartAnalysis.{t,v,k,i,g,max (g+1) r,o,a,b₁,v₁,v₂} Y →
    (StarComponentInputs R G U' →
      StarDirectModels.{g,g,max (g+1) r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃,z₄} R G F U' W) →
    (StarComponentInputs R G U' → ∀ (x : Key G.extension), InRange G x →
      ∀ p : (R.table G.extension).Presentation x,
      p.t = 1 → ∀ (N : p.Counts), (R.ops G.extension).Realizes p N →
      StarOneDiagram.{g,g,max (g+1) r,i,o,t,v,k,a,l,e₁,h,z₂,j₃,d,m₁,n₁} R F N) →
    (∀ x : Key G.extension, InRange G x → StarTestsAt.{g} L x) ∧
    (∀ x : Key G.extension, InRange G x → StarDistinguishedAt L x) ∧
    ∀ ψ, G.CoTempered ψ → (L.ops G.extension).Scalar (G.key ψ)

end Langlands.Endoscopy.CoTempered
