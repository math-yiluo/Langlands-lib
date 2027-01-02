import Langlands.Endoscopy.CoTempered.RegularOrderedApplication
import Langlands.Endoscopy.CoTempered.ArthurSelectedOrbits
import Langlands.Endoscopy.CoTempered.ComponentIntegralRows

/-! # Calibrated comparisons and a diagram on an actual splitting -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketCoordinates Tempered
open PacketTable.Transfers LocalGroup.OrderedOrbits OrderedSwap
open scoped Classical
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart

universe g r i o w t v k a l s e₁ h z₂ j₃ d m₁ n₁ b₁ f b d₁ f₁ q₁ j₂ z₁ s₂ s₃ z₄ z w₁ m₂ n₂ h₂ j₄

set_option maxHeartbeats 6500000 in
/-- Use the calibrated orbit comparisons and a single splitting per maximal
presentation. The component case takes the integral models with the inclusion
of the chosen summand. Compatibility will supply the pairing restriction. -/
def CalibratedOrderedApplicationStatement : Prop :=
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
    let B := withFamilyConjugation.{t,v,k,i,g,max (g+1) r,o}
      (StarBounded.coordinates G.degree rows.coordinates)
    let H := A.P.F.canonicalTopologicalData
    letI := H.topology
    letI := H.valuativeRel
    letI := H.localField
    ∀ (T : (R.table G.extension).Operators.{t,v,k,i,g,r,o,g} A.P.F.Carrier)
      (I : Reflections.{t,v,k,i,g,max (g+1) r,o} (R.table G.extension)),
    Nonempty (OrderedRowApplication.Data.{t,v,k,i,g,r,o,a,l,f,b,d₁,s,z}
      A.P.F.Carrier R G U' F T I) →
    PreservesReflection.{t,v,k,i,g,max (g+1) r,o,a} (R.ops G.extension) G I →
    (∀ (Y : B.Charts (R.ops G.extension) G), UsesReflections.{t,v,k,i,g,max (g+1) r,o,a} I Y →
      ∃ (C : Selection Y)
        (Z : ChartLines.{t,v,k,i,g,max (g+1) r,o,a,g,f,b} (R.ops G.extension) G),
        CalibratedMerges.{t,v,k,i,g,max (g+1) r,o,a,b₁,g,f,b} C Z ∧ CalibratedCuts C Z) →
    (StarComponentInputs R G U' → ∀ (x : Key G.extension), InRange G x →
      x.G = G → ¬ x.G.Tempered x.ψ → ∀ p : (R.table G.extension).Presentation x,
      p.t = 1 → ∃ (N : p.Counts) (D : (R.ops G.extension).Splitting p N),
        (StarDirectModels.{g,g,max (g+1) r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃,z₄} R G F U' W ∧
          StarOneDiagram.{g,g,max (g+1) r,i,o,t,v,k,a,l,e₁,h,z₂,j₃,d,m₁,n₁} R F N) ∨
        ∃ (_ : NonarchimedeanGroup ((R.table G.extension).group x).X)
          (_ : SecondCountableTopology ((R.table G.extension).group x).X),
          ComponentIntegralRows.{g,g,max (g+1) r,i,o,t,v,k,a,l,w₁,m₂,n₂,h₂,j₄} R F N D) →
    (∀ x : Key G.extension, InRange G x → StarDistinguishedAt L x) ∧
    ∀ ψ, G.CoTempered ψ → (L.ops G.extension).Scalar (G.key ψ)

end Langlands.Endoscopy.CoTempered
