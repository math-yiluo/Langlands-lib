import Langlands.Endoscopy.CoTempered.StarFamilyCoverage
import Langlands.Endoscopy.CoTempered.StarFamilyApplication

/-! # Scalar application from bounded rows with component coverage -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketCoordinates
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open Langlands.LocalFactor.CommonClosureWeilDeligne ECR InitialLanglands
open StarPrincipalRow Aubert.General GeneralLinear AubertLevi
open scoped Classical
open Tempered PacketTable.Transfers LocalGroup.OrderedOrbits OrderedSwap
universe g r i o w t v k a l s h j p z f₁ q₁ j₂ z₁ s₂ s₃ y b e
universe e₁ z₂ j₃ d m₁ n₁ b₁ v₁ v₂ f d₁ z₅ h₂ b₂

set_option maxHeartbeats 7000000

/-- On every realized one-block count in range, choose the ordinary family
and diagram or a component diagram. Use the same ordered chart comparisons
for the application to the co-tempered summands. -/
def StarCoveredFamilyApplicationStatement : Prop :=
  OrderedAubertStatement.{t,v,k,i,g,max (g+1) r,o,a,s} →
  OrderedCriteria.{t,v,k,i,g,max (g+1) r,o,a} →
  Classification.OrderedConnectedStatement.{t,v,k,i,g,r,o} →
  OrderedOrbitalStatement.{g,g} →
  PacketTable.Transfers.OrderedMatchingStatement.{t,v,k,i,g,max (g+1) r,o,a,g,z₅} →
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
    Nonempty (OrderedRowApplication.Data.{t,v,k,i,g,r,o,a,l,f,b₂,d₁,s,z₅}
      A.P.F.Carrier R G U' F T I) →
    PreservesReflection.{t,v,k,i,g,max (g+1) r,o,a} (R.ops G.extension) G I →
    (∀ (Y : B.Charts (R.ops G.extension) G), UsesReflections.{t,v,k,i,g,max (g+1) r,o,a} I Y →
      ∃ C : Selection Y, SelectedTests.{t,v,k,i,g,max (g+1) r,o,a,b₁,v₁,v₂} C) →
    let B₀ := L.table G.extension
    let B' := R.table G.extension
    let ordinary :=
      (∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
        B₀.C.kind (B₀.P x).group = .evenO → (B₀.group x).haar.Regular) ∧
      (∀ H K, (B₀.index H).SameFamily (B₀.index K) →
        (B₀.index H).degree % 2 = (B₀.index K).degree % 2 → A.M.sign H = A.M.sign K) ∧
      Nonempty (StarCuspidalTrace U.J A.P S A.E.segment) ∧ (∀ b, BoundedOnWeil (A.E.weil b)) ∧
      (∀ x : TableIrr B₀, (B₀.index x.1).degree ≤ G.degree → (B₀.Y.group x.1).Tempered x.2 →
        ∃ y : Key G.extension, y.G.Tempered y.ψ ∧ ∃ i : (B₀.packet y).Occ,
          x = ⟨(B₀.P y).group,(B₀.packet y).label i⟩) ∧
      InitialTower.StandardLevi.{t,v,k,i,g,max (g+1) r,o,l} B' S ∧
      InitialMVW.Inputs S B' ∧ TableAdmissible B' ∧
      StarFamilyReduction.Data.{g,g,max (g+1) r,i,o,w,t,v,k,a,l,s,h,j,p,z,f₁,q₁,j₂,z₁,s₂,s₃,y,b,e}
        R G F U' W
    (StarComponentInputs R G U' → ∀ (x : Key G.extension), InRange G x →
      ∀ p : (R.table G.extension).Presentation x,
      p.t = 1 → ∀ (N : p.Counts), (R.ops G.extension).Realizes p N →
      StarDiagramCoverage.{g,g,max (g+1) r,i,o,t,v,k,a,l,e₁,h₂,z₂,j₃,d,m₁,n₁} R F N ordinary) →
    (∀ x : Key G.extension, InRange G x → CoveredStarTestsAt L A x) ∧
    (∀ x : Key G.extension, InRange G x → StarDistinguishedAt L x) ∧
    ∀ ψ, G.CoTempered ψ → (L.ops G.extension).Scalar (G.key ψ)

end Langlands.Endoscopy.CoTempered
