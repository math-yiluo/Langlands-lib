import Langlands.Endoscopy.CoTempered.MixedHeadAligned
import Langlands.Endoscopy.CoTempered.MixedOrders

/-! # The selected Jacquet order on a prepared mixed family -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet ECR MixedReplacement MixedEndpoint MixedPlane
open MixedTableScope MixedComponentSelectionTable MixedRealization
open scoped Classical
universe u g r i o w t v k a l h m y₁ z₁ f f₂ s₂
set_option maxHeartbeats 4500000
namespace MixedHead

/-- The comparison, duality and Jacquet lemmas used to prepare a row. -/
structure OrderLemmas : Prop where
  family : MixedHeadFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f₂,s₂,m}
  tempered : MixedHeadTemperedStatement.{t,v,k,i,g,max g r,o,a,w}
  selection : MixedHeadSelectionStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h,f₂,s₂,m}
  inductionData : MixedHeadInductionStatement.{t,v,k,i,g,max g r,o,a,w,m}
  descent : MixedHeadDescentStatement.{t,v,k,i,g,max g r,o,a,w,m}
  transfer : MixedHeadTransferStatement.{t,v,k,i,g,max g r,o,a}
  kernel : MixedKernelStatement.{g,max g r,max g r}
  table : MixedComponentSelectionTableStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h,f₂,s₂}
  bounded : MixedBoundedStatement.{t,v,k,i,g,max g r,o,w,f₂,s₂}
  projection : MixedProjectionStatement.{t,v,k,i,g,max g r,o,w,f₂}
  aligned : MixedHeadAlignedStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h,f₂,s₂,m}
  dual : MixedHeadDualStatement.{t,v,k,i,g,max g r,o,a}
  split : DualSplittingStatement.{g,max g r,max g r,o,t,v,k,i,o,a,0}
  pair : MixedPairingStatement.{t,v,k,i,g,max g r,o,a}
  independent : LocalIndependenceStatement.{t,v,k,i,g,max g r,o}
  assembly : MixedComponentTableAssemblyStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h,f₂,s₂}

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {W : Type w} [DecidableEq W]
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {A : MixedScalar.Coordinates L c C}
    {P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl)}
    {e x z : Key K} {p : (L.table K).Presentation e}
    {U : Rows P.q p x z (MixedShift.replacement c.X C id rfl rfl).blocks A.names.block}
    {T : JacquetTable (L.table K) W} {I : Module.End ℕ (TableIrr (L.table K) →₀ ℕ)}
    {E : Type f₂} [Field E] [TopologicalSpace E] (Hj : TableJacquetData (L.table K) E W)
    (Ω : MixedTail.Scope T.spectrum) (D : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,h,m} P U T I)

/-- Inputs on the two ranks for the given row, before restricting the
positive induction to the family. The last commutation is one step beyond
those in `segment`. -/
structure Geometry where
  base : RankChange P.q.residual.G x.G
  ext : RankChange P.y.G z.G
  tempered : e.G.Tempered e.ψ
  series : Series (L.ops K) P.q p.residual (MixedShift.replacement c.X C id rfl rfl).blocks
  sys : MixedComponentSelectionTable.System.{g,max g r,i,o,w,t,v,k,f₂,s₂} T Hj Ω c.pres.residual.G
  segment : MixedSelectionTable.Segment T Hj Ω C D.swap.occ I
  commute : ∀ v, T.jac C.ρ (C.t+2) (I v) = I (T.jac C.ρ (C.t+2) v)

/-- A single preparation for the two inner inductions. The component order
retains its selected occurrence and product. -/
structure Ordered (R : c.blocks.WeilFamily) where
  Y : Prepared D Ω
  tempered : (L.table K).TemperedMembers p.residual
  unique : Subsingleton (MixedComponentSelect.FamilySelected Y.result.input)
  order : ComponentOrder.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P Y.result.input R

end MixedHead
open MixedHead

/-- Prepare the order over the given Weil family. On the same diagrams,
obtain the duality comparison for any realized counts with the prescribed
images of the dual splitting. -/
def MixedHeadOrdersStatement : Prop :=
  OrderLemmas.{u,g,r,i,o,w,t,v,k,a,l,h,m,f₂,s₂} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {W : Type w} [DecidableEq W]
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {A : MixedScalar.Coordinates L c C}
    {P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl)}
    {e x z : Key K} {p : (L.table K).Presentation e}
    {U : Rows P.q p x z (MixedShift.replacement c.X C id rfl rfl).blocks A.names.block}
    {T : JacquetTable (L.table K) W} {I : Module.End ℕ (TableIrr (L.table K) →₀ ℕ)}
    {E : Type f₂} [Field E] [TopologicalSpace E] (Hj : TableJacquetData (L.table K) E W)
    (Ω : MixedTail.Scope T.spectrum) (D : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,h,m} P U T I)
    (R : c.blocks.WeilFamily),
    C.CaseC → StandardRange (L.table K) → BinaryTempered V → L.PacketInput c.key.G →
    L.ComponentTemperedInput c.key.G → Geometry.{u,g,r,i,o,w,t,v,k,a,l,h,m,f₂,s₂} Hj Ω D →
    MixedOrders.Results.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P R →
    (∀ Y : Prepared D Ω, MixedOrders.Models.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P Y.result.input) →
    Nonempty (Ordered.{u,g,r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f} Ω D R) ∧
    ∀ {N : P.p.Counts} {H : P.q.Counts}, (L.ops K).Realizes P.p N → D.Images H → Nonempty (Linked D N H)

#check MixedHeadOrdersStatement
end Langlands.Endoscopy.CoTempered
