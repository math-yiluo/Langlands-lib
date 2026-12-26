import Langlands.Endoscopy.CoTempered.InitialPower
import Langlands.Endoscopy.CoTempered.StarDirectSteps
import Langlands.Endoscopy.CoTempered.StarComponentInputs

/-! # Initial data for the direct induction on the bounded system -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open scoped Classical
open Langlands.LocalFactor.CommonClosureWeilDeligne Packet ECR InitialLanglands
universe u g r i o w t v k a l s h j p z f₁ q₁ j₂ z₁ s₂ s₃ z₄

set_option maxHeartbeats 5000000

namespace InitialDirect
section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w} [DecidableEq W]
    {Λ : Type l} (S : StandardModules.{g,max g r,l} Λ)
    (T : JacquetTable B W) (U : Equiv.Perm (TableIrr B))

/-- The part of the initial table that depends on a chosen system of operators. -/
structure LocalInputs : Prop where
  standard : ∀ σ : TableOcc B, ∃ m, ∃ x : TableIrr B, Standard S (U.symm σ.code) m x
  fixed : ∀ σ : TableOcc B, InitialDiscrete T.system σ → U.symm σ.code = σ.code
  absent : ∀ σ : TableOcc B, InitialReduced T.system σ →
    TableJacquetData.AbsentTransfer.{t,v,k,i,g,max g r,o,w,z} T.L σ T.jac
  segment : ∀ (σ : TableOcc B) b d, 2 ≤ d → (b,d) ∈ σ.param T.L →
    Nonempty (InitialBounded.Segment (T.familySpectrum σ) b d)

end

/-- The geometric hypotheses for the initial step on the matched row. -/
def AtRow {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S}
    {W : Type w} [DecidableEq W]
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension)))}
    {U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree}
    {Z : StarRowLabels c} (H : StarPowerRow c U Z) (P : c.X.Parabolics) : Prop :=
    let B := L.table G.extension
    LocalInputs.{g,r,i,o,w,t,v,k,l,z} S H.T H.perm ∧
    ∃ (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ))
      (Y : NegativeModels (fieldData c.X.D.factors.F c.X.D.factors.E)
        (tableDualCode H.D.dual H.D.occ) N c.X.dim c.X.φ₀), HEq Y.C P ∧
    letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
    ∃ Q : InitialTower.System Y.N,
      InitialChosen.Routes.{u,g,r,i,o,w,t,v,k,l,h,j,p} S H.T H.perm Z.Z.f N Q
        (fun b => (∃ x : TableOcc B, (b,1) ∈ x.param H.T.L) ∨ b = c.X.block ∧
          B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧ (b,1) ∉ c.X.φ₀)
        (fun b => b ∈ initialGaps c.X.φ₀ ∨ b = c.X.block ∧
          B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧
          (∀ d, (b,d) ∉ c.X.φ₀))

/-- All branches on the same table, with the initial equation replaced by
its standard module and Jacquet hypotheses. -/
def Models {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V))
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
    (W : Type w) [DecidableEq W] : Prop :=
  ∀ c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension))), Function.Surjective c.blocks.basis →
    ∀ Z : StarRowLabels (L := L) (G := G) (A := A) c,
    letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
    ∃ J : TableJacquetData (L.table G.extension) c.X.D.factors.E.field W,
      Nonempty (StarSegmentGeometry.{t,v,k,i,g,max g r,o,w,u,z₄} (F := c.X.D.factors)
        J G.degree Z.M c.blocks.basis) ∧
      ∀ H : StarPowerRow (L := L) (G := G) (A := A) c U Z, J.Actual H.T.jac →
      ∃ P : c.X.Parabolics,
        (c.X.Almost P → AtRow.{u,g,r,i,o,w,t,v,k,a,l,s,h,j,p,z} H P) ∧
        (¬ c.X.Almost P → Nonempty (StarFirstModel c.X c.X.D.factors.E.field P H.T H.D.occ)) ∧
        JacquetRecursion.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃} L (G := G) c P H.T H.D ∧
        (¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseC →
          StarPacketMixed (L.ops G.extension) c.X)

end InitialDirect

/-- Supply the input of the direct packet induction using the original
field and packet comparisons and the initial data on the bounded system. -/
def InitialDirectStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V))
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
    (_rows : StarRowModels (L := L) (G := G) U A) (W : Type w) [DecidableEq W],
    let B := L.table G.extension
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
    InitialTower.StandardLevi B' S → InitialMVW.Inputs S B' → TableAdmissible B' →
    (StarComponentInputs R G U' →
      InitialDirect.Models.{u,g,r,i,o,w,t,v,k,a,l,s,h,j,p,z,f₁,q₁,j₂,z₁,s₂,s₃,z₄} R G F U' W) →
    StarComponentInputs R G U' →
      StarDirectModels.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃,z₄} R G F U' W

end Langlands.Endoscopy.CoTempered
