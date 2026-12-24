import Langlands.Endoscopy.CoTempered.MixedTensorNames
import Langlands.Endoscopy.CoTempered.MixedTensorParity
import Langlands.Endoscopy.Classification.TensorRange

/-! # All block names for the mixed auxiliary construction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedKeys
open scoped Classical
universe u g r i o w t v k a l m

/-- Realize the block names, including the determinant character of every
inducing label, using the given catalog on the whole tower. -/
def MixedCatalogNamesStatement : Prop :=
  MixedTensorNamesStatement.{u,g,r,i,o,w,t,v,k,a,l,m} →
  MixedTensorParityStatement.{u,g,r,i,o,w,t,v,k,a,l,m} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    {Y : Type m} [Group Y] [TopologicalSpace Y] {ρ : ∀ b, ARep nonarchimedean Y (B.C.dim b)}
    (M : B.TensorCatalog ρ), PacketCoordinates B →
    B.OrdinaryDeterminants →
    ∃ I : Names c, TensorTraces c I.block ∧ I.flip = M.exchange ∧
      ∃ line : W → M.T, ∀ z, M.shape (I.block z) = (line z.1,z.2)

#check MixedCatalogNamesStatement
end Langlands.Endoscopy.CoTempered
