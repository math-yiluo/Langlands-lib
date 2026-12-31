import Langlands.Endoscopy.CoTempered.StarFamilyReduction
import Langlands.Endoscopy.CoTempered.ComponentStarRows

/-! # Bounded packet comparisons for a covered one-block count -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketCoordinates
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open Langlands.LocalFactor.CommonClosureWeilDeligne ECR InitialLanglands
open StarPrincipalRow Aubert.General GeneralLinear AubertLevi
open scoped Classical
universe u g r i o w t v k a l s h j p z f₁ q₁ j₂ z₁ s₂ s₃ y b
universe e e₁ h₂ z₂ j₃ d m₁ n₁

set_option maxHeartbeats 7000000

/-- A bounded family of comparisons is enough on the ordinary side of
`StarDiagramCoverage`. On the component side keep the given diagram. -/
def StarFamilyCoverageStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g u r,o,a} V) (G : Index (Quadratic V))
    (C : Comparisons V), (L.componentClaims C).Below G → L.ComponentEarly C G →
    ∀ {Λ : Type l} {S : StandardModules.{g,max g u r,l} Λ}
      (A : StarCommonField.{u,g,max g u r,i,o,t,v,k,l} (L.table G.extension) S)
      (U : PacketTable.AubertFamily.{t,v,k,i,g,max g u r,o,s} (L.table G.extension) G.degree)
      (_rows : StarRowModels.{u,g,max u r,i,o,t,v,k,a,l,s} (L := L) (G := G) U A)
      (W : Type w) [DecidableEq W],
    let B := L.table G.extension
    B.TrivialEndpoint → StarSpectral.InRange (L.transfer G.extension) G.degree →
    B.TensorCatalog A.M.rep → B.OrdinaryDeterminants →
    (∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
      B.C.kind (B.P x).group = .evenO → (B.group x).haar.Regular) →
    (∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.Tempered x.ψ → B.EvenAction x) →
    (∀ H K, (B.index H).SameFamily (B.index K) →
      (B.index H).degree % 2 = (B.index K).degree % 2 → A.M.sign H = A.M.sign K) →
    StarCuspidalTrace U.J A.P S A.E.segment → (∀ b, BoundedOnWeil (A.E.weil b)) →
    (∀ x : TableIrr B, (B.index x.1).degree ≤ G.degree → (B.Y.group x.1).Tempered x.2 →
      ∃ y : Key G.extension, y.G.Tempered y.ψ ∧ ∃ i : (B.packet y).Occ,
        x = ⟨(B.P y).group,(B.packet y).label i⟩) →
    let R := StarBounded.cut G.degree L
    let F := StarBounded.field G.degree A
    let U' := StarBounded.family U
    let B' := R.table G.extension
    InitialTower.StandardLevi.{t,v,k,i,g,max u r,o,l} B' S →
    InitialMVW.Inputs S B' → TableAdmissible B' →
    StarComponentInputs R G U' →
    ∀ {x : Key G.extension} {p : B'.Presentation x} (N : p.Counts),
    StarDiagramCoverage.{u,g,max u r,i,o,t,v,k,a,l,e₁,h₂,z₂,j₃,d,m₁,n₁} R F N
      (StarFamilyReduction.Data.{u,g,r,i,o,w,t,v,k,a,l,s,h,j,p,z,f₁,q₁,j₂,z₁,s₂,s₃,y,b,e}
        R G F U' W) →
    StarDiagramCoverage.{u,g,max u r,i,o,t,v,k,a,l,e₁,h₂,z₂,j₃,d,m₁,n₁} R F N
      (StarDirectModels.{u,g,max u r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃,max ((max g u r)+1) g v}
        R G F U' W)

end Langlands.Endoscopy.CoTempered
