import Langlands.Endoscopy.CoTempered.MixedHeadInduction
import Langlands.Endoscopy.CoTempered.MixedHeadRows
import Langlands.Endoscopy.CoTempered.MixedComponentSelectionTable
import Langlands.Endoscopy.CoTempered.MixedOrdinary

/-! # The two mixed comparisons and the input for Jacquet selection -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet ECR MixedReplacement MixedEndpoint MixedPlane
open MixedTableScope MixedComponentSelectionTable
open scoped Classical
universe u g r i o w t v k a l h f s m
namespace MixedHead
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {names : MixedKeys.Names c}
    (P : MixedKeys.Pair c names (MixedShift.replacement c.X C id rfl rfl))
    {e x z : Key K} {p : B.Presentation e}
    (U : Rows P.q p x z (MixedShift.replacement c.X C id rfl rfl).blocks names.block)
    (T : JacquetTable B W) (I : Module.End ℕ (TableIrr B →₀ ℕ))

/-- Data before either comparison of standard characters or the selection of
a member. The label condition is pointwise on the tempered blocks actually used. -/
structure SelectionData where
  swap : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L
  run : JacquetRun T C.ρ
  source : JacquetHead.Action swap.dual run.U
  dual : MixedPairing.Comparison J P.q.residual P.p.residual
  duality : ∀ v, HEq (dual.dual v) (swap.dual.dual _ v)
  F : Family B x P.q.residual
  V : Family B z P.y
  base : MixedHead.InductionData.{t,v,k,i,g,r,o,a,w,m} J U.base F
  ext : MixedHead.InductionData.{t,v,k,i,g,r,o,a,w,m} J U.ext V
  standard : ∀ j, (I (atom ⟨(B.P x).group,(B.packet x).label j⟩)).mapRange
    (Nat.cast : ℕ → ℂ) Nat.cast_zero = Finsupp.embDomain (tableFiber B (B.P P.q.residual).group)
      (F.character ((B.packet x).label j))
  label : ∀ j b, b ∈ (MixedShift.replacement c.X C id rfl rfl).blocks.base →
    (B.P x).block j = names.block (b.1,b.2,1) → T.L.label x j = (b.1,b.2.val)

variable {P U T I} (L : SelectionData.{u,g,r,i,o,w,t,v,k,a,l,h,m} P U T I)

/-- The comparisons and the base fiber with the specified block and occurrence
coordinates. The larger comparison is retained for ambient induction. -/
structure Choices where
  Q : Comparison x P.q.residual p.residual J (MixedShift.replacement c.X C id rfl rfl).blocks L.F
  base : U.base.Records Q
  A : Comparison z P.y e J
    { (MixedShift.replacement c.X C id rfl rfl).blocks with base :=
      (MixedShift.replacement c.X C id rfl rfl).blocks.extend (MixedShift.replacement c.X C id rfl rfl).blocks.base } L.V
  ext : U.ext.Records A
  fiber : MixedTable.Fiber T.L x
  blocks : Finset.univ.val.map (T.L.label x) = natBlocks (MixedShift.replacement c.X C id rfl rfl).blocks.base
  ordinary : ¬ (B.group P.q.residual).AbelianIndexTwo
  within : Within c.pres.residual.G x.G

variable {L}

def Choices.diagrams (Y : Choices L) : Diagrams.{u,g,r,i,o,w,t,v,k,a,l,h}
    T c.pres.residual.G c C id rfl rfl P.p.residual P.q.residual x p.residual I where
  swap := L.swap
  run := L.run
  source := L.source
  P := L.dual
  same := P.group₀
  ordinary := Y.ordinary
  duality := L.duality
  F := L.F
  Q := Y.Q
  fiber := Y.fiber
  keepOld := U.base.P.keep
  mixed := U.base.P.added ()
  old := Y.base.old
  drop := Y.base.drop
  standard := L.standard
  start := ⟨by change c.pres.residual.G.SameFamily c.pres.residual.G
               cases c.pres.residual.G <;> simp [Index.SameFamily], rfl⟩
  base := Y.within
  blocks := Y.blocks
end MixedHead

open MixedHead in
/-- Recover the two comparisons and the full selection input for either
choice of inner keys. `Result.input` uses the residual comparison and the
same family and coordinate maps as `Choices`. -/
def MixedHeadSelectionStatement : Prop :=
  MixedHeadInductionStatement.{t,v,k,i,g,r,o,a,w,m} →
  MixedHeadDescentStatement.{t,v,k,i,g,r,o,a,w,m} →
  MixedHeadTransferStatement.{t,v,k,i,g,r,o,a} → MixedKernelStatement.{g,r,r} →
  MixedComponentSelectionTableStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f,s} →
  MixedBoundedStatement.{t,v,k,i,g,r,o,w,f,s} → MixedProjectionStatement.{t,v,k,i,g,r,o,w,f} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {names : MixedKeys.Names c}
    {P : MixedKeys.Pair c names (MixedShift.replacement c.X C id rfl rfl)}
    {e x z : Key K} {p : B.Presentation e}
    {U : Rows P.q p x z (MixedShift.replacement c.X C id rfl rfl).blocks names.block}
    {T : JacquetTable B W} {I : Module.End ℕ (TableIrr B →₀ ℕ)}
    {E : Type f} [Field E] [TopologicalSpace E] (H : TableJacquetData B E W)
    (A : MixedTail.Scope T.spectrum) (L : SelectionData.{u,g,r,i,o,w,t,v,k,a,l,h,m} P U T I),
    C.CaseC → StandardRange B → BinaryTempered V → RankChange P.q.residual.G x.G →
    (∀ y, B.Presents y) → p.residual.G.Tempered p.residual.ψ → e.G.Tempered e.ψ →
    J.ECR2 x → J.ECR2 z → J.ECR2 p.residual → J.ECR2 e →
    MixedComponentSelectionTable.System.{g,r,i,o,w,t,v,k,f,s} T H A c.pres.residual.G →
    MixedSelectionTable.Segment T H A C L.swap.occ I →
    ∃ Y : Choices L, Nonempty (Result A Y.diagrams)

end Langlands.Endoscopy.CoTempered
