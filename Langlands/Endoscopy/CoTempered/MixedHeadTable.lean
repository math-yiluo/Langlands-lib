import Langlands.Endoscopy.CoTempered.MixedHeadExtension
import Langlands.Endoscopy.CoTempered.MixedKeyNames
import Langlands.Endoscopy.CoTempered.StarPowerRow
import Langlands.Endoscopy.CoTempered.JacquetInduction
import Langlands.Endoscopy.Classification.LocalIndependence

/-! # Reading both mixed standard characters on the original Jacquet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR MixedEndpoint MixedKeys
open scoped Classical
universe u g r i o w t v k a l s m f q
set_option maxHeartbeats 6000000
namespace MixedHead

/-- The induction operator has support on the target group and gives the
trace of the prescribed constant term at every source occurrence. -/
def Columns {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : B.Transfers.{t,v,k,i,g,r,o,a}}
    {x y z : Key K} {W : Type w} {M : MixedBlocks W} {b : W × ℕ+ × ℕ+ → B.C.Block}
    {U : Maps (B.P x) (B.P y) (B.P z) M b} {F : Family B x y}
    (T : InductionData.{t,v,k,i,g,r,o,a,w,m} D U F) (I : Module.End ℕ (TableIrr B →₀ ℕ)) : Prop :=
  ∀ j, ∃ v : B.S.Irr (B.P y).group →₀ ℕ,
    I (atom ⟨(B.P x).group,(B.packet x).label j⟩) = Finsupp.embDomain (tableFiber B (B.P y).group) v ∧
    ∀ f, B.S.realize (B.P y).group (v.mapRange (Nat.cast : ℕ → ℂ) Nat.cast_zero) f =
      ∑ a, T.gl.theta ((T.J.ct f).gl a) * B.S.theta (B.P x).group ((B.packet x).label j) ((T.J.ct f).rest a)

section
variable {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S}
    {Y : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree}
    {W : Type w} [DecidableEq W]
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension)))}
    {Z : StarRowLabels (L := L) (G := G) (A := A) c} (H : StarPowerRow c Y Z)
    {C : StarChain c.X.φ₀ c.X.p₀} {names : Names c}
    (P : Pair c names (MixedShift.replacement c.X C id rfl rfl))
    {e x z : Key G.extension} {p : (L.table G.extension).Presentation e}
    (U : Rows P.q p x z (MixedShift.replacement c.X C id rfl rfl).blocks names.block)
    (I : Module.End ℕ (TableIrr (L.table G.extension) →₀ ℕ))
local notation "B₀" => L.table G.extension

/-- Two constant terms and the derivative along the chain, on the table
and duality of the scalar induction. The extra column is needed in good type. -/
structure TableData where
  N : ℕ → Module.End ℕ (TableIrr (B₀) →₀ ℕ)
  commute : ∀ d, 2 ≤ d → AubertDerivative H.perm (N d) (H.T.jac C.ρ d)
  dual : MixedPairing.Comparison (L.transfer G.extension) P.q.residual P.p.residual
  duality : ∀ v, HEq (dual.dual v) (Y.J.dual _ v)
  F : Family (B₀) x P.q.residual
  V' : Family (B₀) z P.y
  base : InductionData.{t,v,k,i,g,max g r,o,a,w,m} (L.transfer G.extension) U.base F
  ext : InductionData.{t,v,k,i,g,max g r,o,a,w,m} (L.transfer G.extension) U.ext V'
  standard : Columns base I
  enlarged : (B₀).C.goodType ((B₀).P c.key).group (c.pres.gl c.T.j) →
    Columns ext I ∧ Nonempty (JacquetLineData.{u,g,max g r,i,o,w,t,v,k,a,l,s,f,q} c H.T H.D)
end
end MixedHead
open MixedHead

/-- Construct the selection data and the ambient comparison in good type,
retaining the swap, derivative, dual comparison and standard families. -/
def MixedHeadTableStatement : Prop :=
  LocalIndependenceStatement.{t,v,k,i,g,max g r,o} →
  JacquetInduction.Rules.{u,g,r,i,o,w,t,v,k,a,l,s,f,q} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S}
    {Y : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree}
    {W : Type w} [DecidableEq W]
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension)))}
    {Z : StarRowLabels (L := L) (G := G) (A := A) c} (H : StarPowerRow c Y Z)
    {C : StarChain c.X.φ₀ c.X.p₀} {names : Names c}
    (P : Pair c names (MixedShift.replacement c.X C id rfl rfl))
    {e x z : Key G.extension} {p : (L.table G.extension).Presentation e}
    (U : Rows P.q p x z (MixedShift.replacement c.X C id rfl rfl).blocks names.block)
    (I : Module.End ℕ (TableIrr (L.table G.extension) →₀ ℕ))
    (T : TableData.{u,g,r,i,o,w,t,v,k,a,l,s,m,f,q} H P U I), TensorTraces c names.block →
    ∃ D : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,s,m} P U H.T I,
      D.swap = H.D ∧ D.run.N = T.N ∧ D.run.U = H.perm ∧ D.dual = T.dual ∧ D.F = T.F ∧ D.V = T.V' ∧
      ((L.table G.extension).C.goodType ((L.table G.extension).P c.key).group (c.pres.gl c.T.j) →
        ∃ O : Outer D, HEq O.amb.row (Y.source c.key c.inRange.1.bound c.inRange.1.2))

#check MixedHeadTableStatement
end Langlands.Endoscopy.CoTempered
