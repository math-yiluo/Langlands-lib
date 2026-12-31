import Langlands.Endoscopy.CoTempered.ArthurScalar
import Langlands.Endoscopy.CoTempered.OrderedChartApplication

/-! # Regular operators from the ordered packet rows -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketCoordinates Tempered
open PacketTable.Transfers LocalGroup.OrderedOrbits OrderedSwap
open scoped Classical
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart

universe g r i o t v k a l s b₁ f b d₁ z v₁ v₂
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency.types false

/-- Construct the ordered charts and regular lines on the bounded system.
The analytic tests may use compatible lines or compact models. The resulting scalar
relation is on the original local system. -/
def OrderedArthurApplicationStatement : Prop :=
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
    U.Star → U.Virtual →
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
    (∃! Y : B.Charts (R.ops G.extension) G, UsesReflections I Y) ∧
    (∃ Z : ChartLines.{t,v,k,i,g,max (g+1) r,o,a,g,f,b} (R.ops G.extension) G,
      ∀ x hx p c, letI := (Z x hx p).nonarch
        let J := (Z x hx p).J c
        HEq J.lifts.F F.P.F ∧ HEq J.lifts.E (baseExtension F.P.F) ∧ HEq J.lifts.ψ F.ψF) ∧
    ∀ {Y : B.Charts (R.ops G.extension) G} (C : Selection Y),
      ((ChosenMerge.{t,v,k,i,g,max (g+1) r,o,a,b₁} C ∧
        ∃ Z : ChartLines.{t,v,k,i,g,max (g+1) r,o,a,g,f,b} (R.ops G.extension) G,
          ChosenGeometry C Z) ∨
        SelectedTests.{t,v,k,i,g,max (g+1) r,o,a,b₁,v₁,v₂} C) →
      StarComponentInputs R G U' ∧
        ((∀ x : Key G.extension, InRange G x → StarDistinguishedAt R x) →
          ∀ ψ, G.CoTempered ψ → (L.ops G.extension).Scalar (G.key ψ))

end Langlands.Endoscopy.CoTempered
