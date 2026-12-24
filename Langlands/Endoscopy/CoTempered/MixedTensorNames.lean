import Langlands.Endoscopy.CoTempered.MixedKeyNames
import Langlands.Endoscopy.Classification.TensorCatalog

/-! # Weil labels in a common tensor catalog for a mixed chain -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedKeys
open scoped Classical
universe u g r i o w t v k a l m

/-- Choose the common catalog lines for the residual blocks and the marked
GL block, allowing repetitions and coincidence of the two kinds of labels. -/
def MixedTensorNamesStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    {Y : Type m} [Group Y] [TopologicalSpace Y] {ρ : ∀ b, ARep nonarchimedean Y (B.C.dim b)}
    (M : B.TensorCatalog ρ), PacketCoordinates B →
    ∃ line : W → M.T,
      let block := fun p : W × ℕ+ × ℕ+ => M.shape.symm (line p.1,p.2)
      TensorTraces c block ∧ block (c.X.block,1,c.X.D.factors.b) = c.pres.gl c.T.j ∧
      B.C.dualConj (block (c.X.block,c.X.D.factors.b,1)) = block (c.X.block,c.X.D.factors.b,1)

#check MixedTensorNamesStatement
end Langlands.Endoscopy.CoTempered
