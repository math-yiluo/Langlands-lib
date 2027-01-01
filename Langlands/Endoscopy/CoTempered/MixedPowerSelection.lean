import Langlands.Endoscopy.CoTempered.MixedImageOrders
import Langlands.Endoscopy.CoTempered.MixedHeadExtension
import Langlands.Endoscopy.CoTempered.MixedKeyNames
import Langlands.Endoscopy.CoTempered.StarPowerRow
import Langlands.Endoscopy.CoTempered.StarInducedColumns

/-! # The two standard inductions on an assigned power row -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet ECR MixedReplacement MixedEndpoint
open MixedTableScope MixedComponentSelectionTable MixedRealization MixedHead GeneralLinear
open scoped Classical
universe u g r i o w t v k a l s m f s₂
set_option maxHeartbeats 5200000
set_option maxRecDepth 4200
namespace MixedPowerSelection

/-- The listed parabolic and the standard module identifications at one
of the two tempered remainders. -/
structure Columns {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w}
    {E : Type f} [Field E] [TopologicalSpace E] (D : TableJacquetData B E W)
    {x y : Key K} (F : MixedHead.Family B x y) {n : ℕ}
    (X : SmoothRep.{0,f,max g r} ℂ (GeneralLinear n E)) where
  Q : TableLevi B E (B.P y).group (B.P x).group n
  listed : D.levi (B.P y).group n (B.P x).group = some Q
  standard : ∀ j, Nonempty ((F.standard j).rep.representation.Equiv
    (TableLevi.induced.{t,v,k,i,g,r,o,f} Q X ((B.packet x).label j)).representation)
end MixedPowerSelection

/-- Read both labels and standard characters from the common row, and
use the bounded selection and higher commutation at the assigned swap. -/
def MixedPowerSelectionStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S}
    {U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree}
    {W : Type w} [DecidableEq W]
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension)))}
    {Z : StarRowLabels.{u,g,max g r,i,o,w,t,v,k,a,l} (L := L) (G := G) (A := A) c}
    (H : StarPowerRow.{u,g,max g r,i,o,w,t,v,k,a,l,s} c U Z)
    {C : StarChain c.X.φ₀ c.X.p₀} {D : MixedScalar.Coordinates L c C}
    (P : MixedKeys.Pair c D.names (MixedShift.replacement c.X C id rfl rfl))
    {e x z : Key G.extension} {p : (L.table G.extension).Presentation e}
    (R : Rows P.q p x z (MixedShift.replacement c.X C id rfl rfl).blocks D.names.block)
    {E : Type f} [Field E] [TopologicalSpace E] (J : TableJacquetData (L.table G.extension) E W)
    (Ω : MixedTail.Scope H.T.spectrum) (I : Module.End ℕ (TableIrr (L.table G.extension) →₀ ℕ))
    (X : SmoothRep.{0,f,max g r} ℂ (GeneralLinear (J.rank C.ρ * (C.d-1)) E))
    (F : MixedHead.Family (L.table G.extension) x P.q.residual)
    (Y : MixedHead.Family (L.table G.extension) z P.y)
    (run : JacquetRun H.T C.ρ)
    (dual : MixedPairing.Comparison (L.transfer G.extension) P.q.residual P.p.residual),
    run.U = H.perm → (∀ v, HEq (dual.dual v) (U.J.dual _ v)) →
    MixedKeys.TensorTraces c D.names.block → J.Tower → TableJacquetData.InducedColumns.{t,v,k,i,g,r,o,w,f} J X I →
    MixedPowerSelection.Columns.{g,r,i,o,w,t,v,k,f} J F X →
    MixedPowerSelection.Columns.{g,r,i,o,w,t,v,k,f} J Y X →
    MixedHead.InductionData.{t,v,k,i,g,max g r,o,a,w,m} (L.transfer G.extension) R.base F →
    MixedHead.InductionData.{t,v,k,i,g,max g r,o,a,w,m} (L.transfer G.extension) R.ext Y →
    e.G.Tempered e.ψ → Series (L.ops G.extension) P.q p.residual
      (MixedShift.replacement c.X C id rfl rfl).blocks →
    MixedComponentSelectionTable.System.{g,max g r,i,o,w,t,v,k,f,s₂} H.T J Ω c.pres.residual.G →
    (∀ d, C.d < d → ∀ v, H.T.jac C.ρ d (I v) = I (H.T.jac C.ρ d v)) →
    (∀ ξ : TableOcc (L.table G.extension), Ω.mem ξ → ξ.param H.T.L = c.X.φ₀ → ξ.key.G.degree ≤ G.degree →
      Nonempty (PairOccurrence.MixedSelectionTable.Segment H.T J Ω C ξ I)) →
    ∃ B : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,s,m} P R H.T I,
      B.swap = H.D ∧ U.J = B.swap.dual ∧ B.run = run ∧ B.dual = dual ∧ B.F = F ∧ B.V = Y ∧
      Nonempty (MixedImageOrders.Geometry.{u,g,r,i,o,w,t,v,k,a,l,s,m,f,s₂} J Ω B) ∧
      ∀ M : JacquetAmbient c H.T H.D, (∀ laws : M.Laws, (M.setting laws).Inputs) →
        ∃ O : Outer B, HEq O.amb M

#check MixedPowerSelectionStatement
end Langlands.Endoscopy.CoTempered
