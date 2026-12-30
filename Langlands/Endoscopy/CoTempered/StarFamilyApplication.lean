import Langlands.Endoscopy.CoTempered.OrderedChartApplication
import Langlands.Endoscopy.CoTempered.StarFamilyModels
import Langlands.Endoscopy.CoTempered.StarFamilyLevi

/-! # The scalar application with comparisons for a bounded packet family -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketCoordinates
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open Langlands.LocalFactor.CommonClosureWeilDeligne ECR InitialLanglands
open StarPrincipalRow Aubert.General GeneralLinear AubertLevi
open scoped Classical
universe u g r i o w t v k a l s h j p z f₁ q₁ j₂ z₁ s₂ s₃ y b

set_option maxHeartbeats 5000000

/-- At each marked case use one Jacquet datum for all packet labels.
For each present segment use the GL and Levi comparisons, including the
separate split-plane comparison for the interior of a triple. -/
def StarFamilyComparisons {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g u r,o,a} V) (G : Index (Quadratic V))
    {Λ : Type l} {S : StandardModules.{g,max g u r,l} Λ}
    (A : StarCommonField.{u,g,max g u r,i,o,t,v,k,l} (L.table G.extension) S)
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g u r,o,s} (L.table G.extension) G.degree)
    (W : Type w) [DecidableEq W] : Prop :=
  let B := L.table G.extension
  ∀ c : StarPacketCase.{u,g,max g u r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension))), Function.Surjective c.blocks.basis →
    ∀ Z : StarRowLabels.{u,g,max u r,i,o,w,t,v,k,a,l} (L := L) (G := G) (A := A) c,
    let T := fieldData c.X.D.factors.F c.X.D.factors.E
    letI := T.topology
    ∃ (J : TableJacquetData B c.X.D.factors.E.field W)
      (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ
        (GeneralLinear n c.X.D.factors.E.field) → Prop),
      J.SegAttached T.toLocalFieldData attached ∧ J.Tower ∧ Nonempty J.Signs ∧
      (∀ H m H' P, J.levi H m H' = some P → P.FiniteSeries) ∧
      (∀ ρ, J.rank ρ = (c.blocks.basis ρ).1.val) ∧
      (∀ jac, J.Actual jac → ∀ (σ : TableOcc B) (ρ : W) (d : ℕ),
        2 ≤ d → (ρ,d) ∈ σ.param Z.M → ∀ C : TableShortening Z.M σ ρ d, σ.key.G.SameFamily C.key.G →
        OrbitRow.{t,v,k,i,g,r,o,a,w,u,y,b} (L.transfer G.extension) J Z.M G.degree jac C) ∧
      (∀ (σ : TableOcc B) (ρ : W) (d : ℕ), 2 ≤ d → (ρ,d) ∈ σ.param Z.M →
        StarFamilyLevi.Models.{t,v,k,i,g,r,o,a,w,u} (L.ops G.extension) T J Z.M G.degree σ ρ d) ∧
      ∀ H : StarPowerRow.{u,g,max u r,i,o,w,t,v,k,a,l,s} (L := L) (G := G) (A := A) c U Z,
      J.Actual H.T.jac →
      (∀ (σ : TableOcc B) ρ d, 2 ≤ d → (ρ,d) ∈ σ.param H.T.L →
        Nonempty (InitialBounded.Segment (H.T.familySpectrum σ) ρ d)) →
      ∃ P : c.X.Parabolics,
        (c.X.Almost P → InitialDirect.AtRow.{u,g,max u r,i,o,w,t,v,k,a,l,s,h,j,p,z} H P) ∧
        (¬ c.X.Almost P → Nonempty (StarFirstModel c.X c.X.D.factors.E.field P H.T H.D.occ)) ∧
        JacquetRecursion.{u,g,max u r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃} L (G := G) c P H.T H.D ∧
        (¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseC →
          StarPacketMixed (L.ops G.extension) c.X)

open Tempered PacketTable.Transfers LocalGroup.OrderedOrbits OrderedSwap
universe e₁ z₂ j₃ d m₁ n₁ b₁ v₁ v₂ f d₁ z₅ h₂ b₂

/-- The tests, distinguished actions and scalar relation from the bounded
family comparisons, the ordered charts and the single-factor diagrams. -/
def StarFamilyApplicationStatement : Prop :=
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
    (∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
      B₀.C.kind (B₀.P x).group = .evenO → (B₀.group x).haar.Regular) →
    (∀ H K, (B₀.index H).SameFamily (B₀.index K) →
      (B₀.index H).degree % 2 = (B₀.index K).degree % 2 → A.M.sign H = A.M.sign K) →
    StarCuspidalTrace U.J A.P S A.E.segment →
    (∀ x : TableIrr B₀, (B₀.index x.1).degree ≤ G.degree → (B₀.Y.group x.1).Tempered x.2 →
      ∃ y : Key G.extension, y.G.Tempered y.ψ ∧ ∃ i : (B₀.packet y).Occ,
        x = ⟨(B₀.P y).group,(B₀.packet y).label i⟩) →
    let B' := R.table G.extension
    InitialTower.StandardLevi.{t,v,k,i,g,max (g+1) r,o,l} B' S →
    InitialMVW.Inputs S B' → TableAdmissible B' →
    (StarComponentInputs R G U' →
      StarFamilyComparisons.{g,g,max (g+1) r,i,o,w,t,v,k,a,l,s,h,j,p,z,f₁,q₁,j₂,z₁,s₂,s₃,y,b}
        R G F U' W) →
    (StarComponentInputs R G U' → ∀ (x : Key G.extension), InRange G x →
      ∀ p : (R.table G.extension).Presentation x,
      p.t = 1 → ∀ (N : p.Counts), (R.ops G.extension).Realizes p N →
      StarOneDiagram.{g,g,max (g+1) r,i,o,t,v,k,a,l,e₁,h₂,z₂,j₃,d,m₁,n₁} R F N) →
    (∀ x : Key G.extension, InRange G x → StarTestsAt.{g} L x) ∧
    (∀ x : Key G.extension, InRange G x → StarDistinguishedAt L x) ∧
    ∀ ψ, G.CoTempered ψ → (L.ops G.extension).Scalar (G.key ψ)

end Langlands.Endoscopy.CoTempered
