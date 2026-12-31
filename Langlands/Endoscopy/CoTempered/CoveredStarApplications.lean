import Langlands.Endoscopy.CoTempered.ComponentStarRows
import Langlands.Endoscopy.CoTempered.OrderedChartApplication
import Langlands.Endoscopy.CoTempered.StarDistinguishedReduction

/-! # Ordered and component applications with a choice of scalar tests

The one-block premise is chosen at each realized count, before requesting
recursive models. Both forms of test give the same distinguished action.
These are conditional formulations of the reductions in AGIKMS,
arXiv:2410.13504v3, §§6–7, pp. 103–119.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketCoordinates Tempered
open PacketTable.Transfers LocalGroup.OrderedOrbits
open scoped Classical

section
universe u t v k i g r o a l

/-- Restore the chosen tests from the bounded table on the same field. -/
def CoveredStarUncutStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    (N : ℕ) {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    (A : StarCommonField.{u,g,r,i,o,t,v,k,l} (L.table K) S) (x : Key K), x.G.degree ≤ N →
    CoveredStarTestsAt (StarBounded.cut N L) (StarBounded.field N A) x → CoveredStarTestsAt L A x
end

section
open GenericIntertwining
universe u g r i o w t v k a l s e₁ h z₂ j₃ d m₁ n₁ z₃ b₁ v₁ v₂ f b d₁ j m n q f₁ q₁ j₂ z₁ s₂ s₃ h₀ j₀ p₀ z₀ z₄ z₅

set_option maxHeartbeats 6500000 in
/-- Component packet inputs and segment models on the original branch. -/
def CoveredStarComponentApplicationStatement : Prop :=
  StarComponentLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,e₁,h,z₂,j₃,d,m₁,n₁,z₃,b₁,v₁,v₂,f,b,d₁,j,m,n} →
  ComponentHNTExistenceStatement.{t,v,k,i,g,max g r,o,a,l} →
  ComponentStarFieldTestsStatement.{u,g,max g r,i,o,t,v,k,a,l} →
  StarDistinguishedReductionStatement.{t,v,k,i,g,max g r,o,a,s,z₃} →
  OrderedNormalizationStatement.{u,t,v,k,i,g,r,o,a,l,f,b,d₁,z₅} →
  OrderedOrbitalStatement.{g,u} → Transfer.MatchingStatement.{u} →
  StarOddRestrictionStatement.{u,g,max g r,i,o,w,t,v,k} →
  TableSeparationStatement.{u,g,max g r,i,o,w,t,v,k} →
  StarComponentPowerStatement.{u,g,r,i,o,w,t,v,k,a,l,s,q,f₁,q₁,j₂,z₁,s₂,s₃,h₀,j₀,p₀,z₀,z₄} →
  StarJointLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,q,f₁,q₁,j₂,z₁} →
  StarPowerLemmas.{t,v,k,i,g,max g r,o,a,w,u} →
  InitialBranchStatement.{u,g,r,i,o,w,t,v,k,a,l,s,h₀,j₀,p₀,z₀} →
  InitialMVWStatement.{g,max g r,i,o,w,t,v,k,l} →
  InitialMovesStatement.{g,r,i,o,w,t,v,k,l,u} →
  InitialPackingStatement.{g,r,i,o,w,t,v,k,l} →
  InitialBoundedStatement.{w,t,v,k,i,g,max g r,o,h₀,j₀,p₀} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V)),
    L.PacketInput G → L.ComponentTemperedInput G → StarTablePairings L G →
    (L.table G.extension).TrivialEndpoint →
    StandardRange (L.table G.extension) →
    ∀ {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
      (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
      (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
      (rows : StarRowModels (L := L) (G := G) U A), U.Star → U.Virtual →
    StarSpectral.InRange (L.transfer G.extension) G.degree →
    ∀ (W : Type w) [DecidableEq W], Nonempty (W ≃ A.P.Label) →
    let R := StarBounded.cut G.degree L
    let F := StarBounded.field G.degree A
    let U' := StarBounded.family U
    let C := StarBounded.coordinates G.degree rows.coordinates
    ∀ (M : (R.table G.extension).Models) (I : OrderedSwap.Reflections (R.table G.extension)),
    OrderedSwap.ChartData.{u,t,v,k,i,g,r,o,a,l,f,b,d₁,s,z₃,j,m,n,z₅} R G U' F M I →
    ∀ (Y : C.Charts (R.ops G.extension) G), ChartAnalysis.{t,v,k,i,g,max g r,o,a,b₁,v₁,v₂} Y →
    (StarComponentInputs R G U' → ∀ (x : Key G.extension), InRange G x →
      ∀ p : (R.table G.extension).Presentation x,
      p.t = 1 → ∀ (N : p.Counts), (R.ops G.extension).Realizes p N →
      StarDiagramCoverage.{u,g,r,i,o,t,v,k,a,l,e₁,h,z₂,j₃,d,m₁,n₁} R F N
        (StarSegmentModels.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃,h₀,j₀,p₀,z₀,z₄} R G F U' W)) →
    (∀ x : Key G.extension, InRange G x → StarDistinguishedAt L x) ∧
    ∀ ψ, G.CoTempered ψ → (L.ops G.extension).Scalar (G.key ψ)
end

section
open GenericIntertwining
universe u g r i o w t v k a l s e₁ h z₂ j₃ d m₁ n₁ z₃ b₁ v₁ v₂ f b d₁ j m n f₁ q₁ j₂ z₁ s₂ s₃ z₄ z₅

set_option maxHeartbeats 6500000 in
/-- Use the direct models on the original branch and restore the chosen tests. -/
def CoveredStarDirectApplicationStatement : Prop :=
  StarComponentLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,e₁,h,z₂,j₃,d,m₁,n₁,z₃,b₁,v₁,v₂,f,b,d₁,j,m,n} →
  ComponentHNTExistenceStatement.{t,v,k,i,g,max g r,o,a,l} →
  ComponentStarFieldTestsStatement.{u,g,max g r,i,o,t,v,k,a,l} →
  StarDistinguishedReductionStatement.{t,v,k,i,g,max g r,o,a,s,z₃} →
  OrderedNormalizationStatement.{u,t,v,k,i,g,r,o,a,l,f,b,d₁,z₅} →
  OrderedOrbitalStatement.{g,u} → Transfer.MatchingStatement.{u} →
  StarDirectStepsStatement.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃,z₄} →
  StarRowLemmas.{u,g,r,i,o,w,t,v,k,a,l,s} →
  StarPowerLemmas.{t,v,k,i,g,max g r,o,a,w,u} →
  CoveredStarUncutStatement.{u,t,v,k,i,g,max g r,o,a,l} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V)),
    L.PacketInput G → L.ComponentTemperedInput G → StarTablePairings L G →
    (L.table G.extension).TrivialEndpoint →
    StandardRange (L.table G.extension) →
    ∀ {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
      (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
      (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
      (rows : StarRowModels (L := L) (G := G) U A), U.Star → U.Virtual →
    StarSpectral.InRange (L.transfer G.extension) G.degree →
    ∀ (W : Type w) [DecidableEq W], Nonempty (W ≃ A.P.Label) →
    let R := StarBounded.cut G.degree L
    let F := StarBounded.field G.degree A
    let U' := StarBounded.family U
    let C := StarBounded.coordinates G.degree rows.coordinates
    ∀ (M : (R.table G.extension).Models) (I : OrderedSwap.Reflections (R.table G.extension)),
    OrderedSwap.ChartData.{u,t,v,k,i,g,r,o,a,l,f,b,d₁,s,z₃,j,m,n,z₅} R G U' F M I →
    ∀ (Y : C.Charts (R.ops G.extension) G), ChartAnalysis.{t,v,k,i,g,max g r,o,a,b₁,v₁,v₂} Y →
    (StarComponentInputs R G U' → ∀ (x : Key G.extension), InRange G x →
      ∀ p : (R.table G.extension).Presentation x,
      p.t = 1 → ∀ (N : p.Counts), (R.ops G.extension).Realizes p N →
      StarDiagramCoverage.{u,g,r,i,o,t,v,k,a,l,e₁,h,z₂,j₃,d,m₁,n₁} R F N
        (StarDirectModels.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃,z₄} R G F U' W)) →
    (∀ x : Key G.extension, InRange G x → CoveredStarTestsAt L A x) ∧
    (∀ x : Key G.extension, InRange G x → StarDistinguishedAt L x) ∧
    ∀ ψ, G.CoTempered ψ → (L.ops G.extension).Scalar (G.key ψ)
end

section
open OrderedSwap
universe g r i o w t v k a l s e₁ h z₂ j₃ d m₁ n₁ b₁ v₁ v₂ f b d₁ f₁ q₁ j₂ z₁ s₂ s₃ z₄ z

set_option maxHeartbeats 6500000 in
/-- Ordered operator data and analysis on the given chart. -/
def CoveredOrderedScalarApplicationStatement : Prop :=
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
    (StarComponentInputs R G U' → ∀ (x : Key G.extension), InRange G x →
      ∀ p : (R.table G.extension).Presentation x,
      p.t = 1 → ∀ (N : p.Counts), (R.ops G.extension).Realizes p N →
      StarDiagramCoverage.{g,g,max (g+1) r,i,o,t,v,k,a,l,e₁,h,z₂,j₃,d,m₁,n₁} R F N
        (StarDirectModels.{g,g,max (g+1) r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃,z₄} R G F U' W)) →
    (∀ x : Key G.extension, InRange G x → CoveredStarTestsAt L A x) ∧
    (∀ x : Key G.extension, InRange G x → StarDistinguishedAt L x) ∧
    ∀ ψ, G.CoTempered ψ → (L.ops G.extension).Scalar (G.key ψ)
end

section
open OrderedSwap
universe g r i o w t v k a l s e₁ h z₂ j₃ d m₁ n₁ b₁ v₁ v₂ f b d₁ f₁ q₁ j₂ z₁ s₂ s₃ z₄ z

set_option maxHeartbeats 6500000 in
/-- Ordered operator data and selected comparisons on charts respecting the reflections. -/
def CoveredOrderedChartApplicationStatement : Prop :=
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
      ∃ C : Selection Y, SelectedTests.{t,v,k,i,g,max (g+1) r,o,a,b₁,v₁,v₂} C) →
    (StarComponentInputs R G U' → ∀ (x : Key G.extension), InRange G x →
      ∀ p : (R.table G.extension).Presentation x,
      p.t = 1 → ∀ (N : p.Counts), (R.ops G.extension).Realizes p N →
      StarDiagramCoverage.{g,g,max (g+1) r,i,o,t,v,k,a,l,e₁,h,z₂,j₃,d,m₁,n₁} R F N
        (StarDirectModels.{g,g,max (g+1) r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃,z₄} R G F U' W)) →
    (∀ x : Key G.extension, InRange G x → CoveredStarTestsAt L A x) ∧
    (∀ x : Key G.extension, InRange G x → StarDistinguishedAt L x) ∧
    ∀ ψ, G.CoTempered ψ → (L.ops G.extension).Scalar (G.key ψ)
end

end Langlands.Endoscopy.CoTempered
