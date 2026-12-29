import Langlands.Endoscopy.CoTempered.StarFamilyRows
import Langlands.Endoscopy.CoTempered.InitialDirect

/-! # Common segment models for the initial and recursive cases -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketCoordinates
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open Langlands.LocalFactor.CommonClosureWeilDeligne ECR InitialLanglands
open StarPrincipalRow Aubert.General GeneralLinear AubertLevi
open scoped Classical
universe u g r i o w t v k a l s h j p z f₁ q₁ j₂ z₁ s₂ s₃ y b

set_option maxHeartbeats 5000000

/-- At each marked case fix one Jacquet datum with GL models at all
present blocks. The branches can use the resulting segment comparisons
at the matched Jacquet table. -/
def StarFamilyModels {V : Type t} [Group V] [TopologicalSpace V]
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
        StarFamilyHeads.Models.{t,v,k,i,g,r,o,a,w,u} (L.ops G.extension) T J Z.M G.degree σ ρ d) ∧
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

/-- Supply the models used by the direct scalar induction without assuming
the initial equation, the segment comparisons or the Jacquet geometry. -/
def StarFamilyModelsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g u r,o,a} V) (G : Index (Quadratic V))
    (C : Comparisons V), (L.componentClaims C).Below G → L.ComponentEarly C G →
    ∀ {Λ : Type l} {S : StandardModules.{g,max g u r,l} Λ}
      (A : StarCommonField.{u,g,max g u r,i,o,t,v,k,l} (L.table G.extension) S)
      (U : PacketTable.AubertFamily.{t,v,k,i,g,max g u r,o,s} (L.table G.extension) G.degree)
      (_rows : StarRowModels.{u,g,max u r,i,o,t,v,k,a,l,s} (L := L) (G := G) U A)
      (W : Type w) [DecidableEq W],
    let B := L.table G.extension
    B.TensorCatalog A.M.rep → B.OrdinaryDeterminants →
    (∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
      B.C.kind (B.P x).group = .evenO → (B.group x).haar.Regular) →
    (∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.Tempered x.ψ → B.EvenAction x) →
    (∀ H K, (B.index H).SameFamily (B.index K) →
      (B.index H).degree % 2 = (B.index K).degree % 2 → A.M.sign H = A.M.sign K) →
    StarCuspidalTrace U.J A.P S A.E.segment →
    (∀ x : TableIrr B, (B.index x.1).degree ≤ G.degree → (B.Y.group x.1).Tempered x.2 →
      ∃ y : Key G.extension, y.G.Tempered y.ψ ∧ ∃ i : (B.packet y).Occ,
        x = ⟨(B.P y).group,(B.packet y).label i⟩) →
    let R := StarBounded.cut G.degree L
    let F := StarBounded.field G.degree A
    let U' := StarBounded.family U
    let B' := R.table G.extension
    InitialTower.StandardLevi.{t,v,k,i,g,max u r,o,l} B' S →
    InitialMVW.Inputs S B' → TableAdmissible B' →
    (StarComponentInputs R G U' →
      StarFamilyModels.{u,g,r,i,o,w,t,v,k,a,l,s,h,j,p,z,f₁,q₁,j₂,z₁,s₂,s₃,y,b} R G F U' W) →
    StarComponentInputs R G U' →
      StarDirectModels.{u,g,max u r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃,max ((max g u r)+1) g v}
        R G F U' W

end Langlands.Endoscopy.CoTempered
