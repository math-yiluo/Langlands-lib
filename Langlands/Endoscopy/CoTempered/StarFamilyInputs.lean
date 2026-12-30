import Langlands.Endoscopy.CoTempered.StarFamilyApplication
import Langlands.Endoscopy.CoTempered.StarFamilyAssembly

/-! # Geometric data for the bounded family in the scalar induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketCoordinates
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open Langlands.LocalFactor.CommonClosureWeilDeligne ECR InitialLanglands
open StarPrincipalRow Aubert.General GeneralLinear AubertLevi
open scoped Classical
universe u g r i o w t v k a l s h j p z f₁ q₁ j₂ z₁ s₂ s₃ y b

set_option maxHeartbeats 5000000

/-- A common Jacquet tower with orbit positions, transfer and presentation
comparisons, followed by the induction branches on its actual multiplicities. -/
def StarFamilyInputs {V : Type t} [Group V] [TopologicalSpace V]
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
      J.SegAttached T.toLocalFieldData attached ∧ J.AttachedRank attached ∧ J.Tower ∧ Nonempty J.Signs ∧
      (∀ H m H' P, J.levi H m H' = some P → P.FiniteSeries) ∧
      (∀ ρ, J.rank ρ = (c.blocks.basis ρ).1.val) ∧
      StarFamilyAssembly.Rows.{t,v,k,i,g,max u r,o,a,w,u,y,b} (L.ops G.extension) T J Z.M
        G.degree attached ∧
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

/-- On the restriction to the ambient degree, these inputs imply the
family comparisons used in the scalar application. -/
def StarFamilyInputsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g u r,o,a} V) (G : Index (Quadratic V)),
    L.ComponentTemperedInput G → StarSpectral.InRange (L.transfer G.extension) G.degree →
    ∀ {Λ : Type l} {S : StandardModules.{g,max g u r,l} Λ}
      (A : StarCommonField.{u,g,max g u r,i,o,t,v,k,l} (L.table G.extension) S)
      (U : PacketTable.AubertFamily.{t,v,k,i,g,max g u r,o,s} (L.table G.extension) G.degree)
      (_rows : StarRowModels.{u,g,max u r,i,o,t,v,k,a,l,s} (L := L) (G := G) U A)
      (W : Type w) [DecidableEq W],
    let B := L.table G.extension
    B.TrivialEndpoint → B.TensorCatalog A.M.rep → B.OrdinaryDeterminants →
    (∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
      B.C.kind (B.P x).group = .evenO → (B.group x).haar.Regular) →
    (∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.Tempered x.ψ → B.EvenAction x) →
    let R := StarBounded.cut G.degree L
    let F := StarBounded.field G.degree A
    let U' := StarBounded.family U
    StarTablePairings R G →
    StarFamilyInputs.{u,g,r,i,o,w,t,v,k,a,l,s,h,j,p,z,f₁,q₁,j₂,z₁,s₂,s₃,y,b} R G F U' W →
    StarFamilyComparisons.{u,g,max u r,i,o,w,t,v,k,a,l,s,h,j,p,z,f₁,q₁,j₂,z₁,s₂,s₃,y,b}
      R G F U' W

end Langlands.Endoscopy.CoTempered
