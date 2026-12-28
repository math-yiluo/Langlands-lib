import Langlands.Endoscopy.CoTempered.InitialDirect
import Langlands.Endoscopy.CoTempered.InitialLift
import Langlands.Endoscopy.CoTempered.InitialSelfDual

/-! # The original table suffices for the initial row -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter GeneralLinear ECR Packet Finsupp
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open AubertLevi InitialAction InitialLanglands
open scoped Classical
universe u g r i o w t v k a l s h j p z
set_option maxHeartbeats 6000000

/-- Supply the negative models and all their route data from the original Jacquet table,
with the leading induction comparison made at the literal reflected factor. -/
def InitialOriginalStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max (g+1) r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max (g+1) r,l} Λ}
    {A : StarCommonField.{u,g,max (g+1) r,i,o,t,v,k,l} (L.table G.extension) S}
    {W : Type w} [DecidableEq W]
    {c : StarPacketCase.{u,g,max (g+1) r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension)))}
    {U : PacketTable.AubertFamily.{t,v,k,i,g,max (g+1) r,o,s} (L.table G.extension) G.degree}
    {Z : StarRowLabels c} (H : StarPowerRow c U Z) (P : c.X.Parabolics),
    let B := L.table G.extension
    let Y := fieldData c.X.D.factors.F c.X.D.factors.E
    letI := Y.topology
    let use := fun b => (∃ x : TableOcc B, (b,1) ∈ x.param H.T.L) ∨ b = c.X.block ∧
      B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧ (b,1) ∉ c.X.φ₀
    let isolated := fun b => b ∈ initialGaps c.X.φ₀ ∨ b = c.X.block ∧
      B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧ (∀ d, (b,d) ∉ c.X.φ₀)
    ∀ (J : TableJacquetData B c.X.D.factors.E.field W) (Q : InitialTower.System.{t,v,k,i,g,max (g+1) r,o,w,u} J)
      (cE : c.X.D.factors.E.field ≃+* c.X.D.factors.E.field)
      (hc : Continuous cE.toEquiv.toFun) (hc' : Continuous cE.symm.toEquiv.toFun)
      (att : W → ∀ n, SmoothRep.{0,u,max (g+1) r} ℂ (GeneralLinear n c.X.D.factors.E.field) → Prop),
      let φ := fun b => dualAction (J.rank b) cE hc hc'
      let N := fun b d => transport H.perm (H.T.jac b d)
      (∀ b, J.rank b = (c.blocks.basis b).1.val) → J.AttachedRank att →
      J.SegAttached Y.toLocalFieldData att → J.Actual H.T.jac → Entries J φ H.D.dual →
      (∀ b n A, att b n A → ∃ z, InitialDualTrace c.X.D.factors c.blocks.basis b z ∧
        att z n (SmoothRep.pullback (dualAction n cE hc hc') A)) →
      (∃ C, HEq C P ∧ J.LeviMatch H.D.occ.code.1 C) →
      InitialDirect.LocalInputs.{g,max (g+1) r,i,o,w,t,v,k,l,z} S H.T H.perm →
      (∀ b, use b → TableJacquetData.ActualInduction.{t,v,k,i,g,max (g+1) r,o,w,u} J b 1 (Q.A b)) →
      (∀ b, use b → InitialCut.Line.{w,t,v,k,i,g,max (g+1) r,o,h,j,p} H.T b (InitialTower.data.{t,v,k,i,g,max (g+1) r,o,w,u} Q b)) →
      (∀ b, isolated b → InitialMovement H.T.system H.T.spectrum.code H.perm.symm b
        (InitialReconstruction.kept.{g,max (g+1) r,i,o,w,t,v,k,u} Q b)) →
      (∀ (σ τ : TableOcc B) b m y, InitialReduced H.T.system σ → InitialReduced H.T.system τ →
        (b,1) ∈ H.T.system.param σ → (H.T.system.param τ).count (b,1) ≤ 1 → 0 < m + y →
        (N b 1 ^ (m+1)) (single (H.perm.symm σ.code) 1) = 0 →
        ascentJacquet N b m y (single (H.perm.symm σ.code) 1) (H.perm.symm τ.code) ≠ 0 →
        J.Reaches b (H.perm.symm σ.code).1 (m+y) (H.perm.symm τ.code).1 →
        Nonempty (InitialReconstruction.Word.{g,max (g+1) r,i,o,w,t,v,k,l,u} S Z.Z.f N Q (H.perm.symm σ.code)
          (H.perm.symm τ.code) b m y)) →
      InitialMoves.Inputs.{g,max (g+1) r,i,o,w,t,v,k,l,u} S Z.Z.f (reflected J φ) →
      InitialDirect.AtRow.{u,g,max (g+1) r,i,o,w,t,v,k,a,l,s,h,j,p,z} H P

end Langlands.Endoscopy.CoTempered
