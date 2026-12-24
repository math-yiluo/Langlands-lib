import Langlands.Endoscopy.CoTempered.MixedKeyNames
import Langlands.Endoscopy.Classification.TensorCatalog

/-! # Good type under a simultaneous change of both lengths -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedKeys
open scoped Classical
universe u g r i o w t v k a l m

/-- An inducing Weil label gives a self-dual block at lengths `(1,1)`.
The changed blocks have good type at the prescribed parity of the lengths. -/
def MixedTensorParityStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    {Y : Type m} [Group Y] [TopologicalSpace Y] {ρ : ∀ b, ARep nonarchimedean Y (B.C.dim b)}
    (M : B.TensorCatalog ρ), PacketCoordinates B →
    ∀ block, TensorTraces c block →
      (∀ b, (∃ n, (b,n) ∈ c.X.φ₀) → B.C.dualConj (block (b,1,1)) = block (b,1,1)) ∧
      ∀ b (l m : ℕ+), allowed c b ((l.val + m.val - 1) % 2) →
        B.C.goodType (B.P c.pres.residual).group (block (b,l,m))

#check MixedTensorParityStatement
end Langlands.Endoscopy.CoTempered
