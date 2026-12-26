import Langlands.Endoscopy.CoTempered.InitialChosen
import Langlands.Endoscopy.CoTempered.StarPowerRow

/-! # Initial data for the induction on packetwise powers -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind ECR Packet InitialLanglands
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w t v k a l s h j p z

set_option maxHeartbeats 4000000

/-- Evaluate the initial equation with the labels, duality and comparison of
an arbitrary power row. The negative models use the given parabolics. -/
def InitialPowerStatement : Prop :=
  JacquetProjectionStatement.{g,r,max (g+1) (r+1) v} →
  FieldExchangeStatement.{u,t,v,k,i,g,max g r,o} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S}
    {W : Type w} [DecidableEq W]
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension)))}
    {U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree}
    {Z : StarRowLabels c} (H : StarPowerRow c U Z) (P : c.X.Parabolics),
    let B := L.table G.extension
    Function.Surjective c.blocks.basis → PacketCoordinates B →
    (∀ b, ∃ d, A.M.Swapped b d) →
    (∀ H K, (B.index H).SameFamily (B.index K) →
      (B.index H).degree % 2 = (B.index K).degree % 2 → A.M.sign H = A.M.sign K) →
    StarCuspidalTrace U.J A.P S A.E.segment →
    InitialChosen.Table.{g,r,i,o,w,t,v,k,l,z} S H.T H.perm G.degree →
    ∀ (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ))
      (Y : NegativeModels (fieldData c.X.D.factors.F c.X.D.factors.E)
        (tableDualCode H.D.dual H.D.occ) N c.X.dim c.X.φ₀), HEq Y.C P →
    letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
    ∀ Q : InitialTower.System Y.N,
      InitialChosen.Routes.{u,g,r,i,o,w,t,v,k,l,h,j,p} S H.T H.perm Z.Z.f N Q
        (fun b => (∃ x : TableOcc B, (b,1) ∈ x.param H.T.L) ∨ b = c.X.block ∧
          B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧ (b,1) ∉ c.X.φ₀)
        (fun b => b ∈ initialGaps c.X.φ₀ ∨ b = c.X.block ∧
          B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧
          (∀ d, (b,d) ∉ c.X.φ₀)) →
      c.X.Almost P → c.X.D.Equation

end Langlands.Endoscopy.CoTempered
