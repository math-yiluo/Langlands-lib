import Langlands.Endoscopy.CoTempered.MixedCatalogNames
import Langlands.Endoscopy.CoTempered.MixedRowCoordinates
import Langlands.Endoscopy.CoTempered.StarSegmentIndex
import Langlands.Endoscopy.CoTempered.StarInfinitesimal

/-! # Mixed coordinates and smaller presentations on an assigned packet row -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter MixedKeys MixedScalar
open scoped Classical
universe u g r i o w t v k a l s

/-- The common coordinates on a realized row in case (4c). The unique
segment label, the catalog exchange and the smaller pair are compatible
with the same choice of replacement blocks. -/
def MixedCatalogCoordinatesStatement : Prop :=
  MixedCatalogNamesStatement.{u,g,max g r,i,o,w,t,v,k,a,l,u} →
  MixedTensorNamesStatement.{u,g,max g r,i,o,w,t,v,k,a,l,u} →
  MixedTensorParityStatement.{u,g,max g r,i,o,w,t,v,k,a,l,u} →
  MixedKeysStatement.{u,g,max g r,i,o,w,t,v,k,a,l} →
  StarSegmentIndexStatement.{u,g,r,i,o,w,t,v,k,a,l} →
  StarInfinitesimalStatement.{u,g,max g r,i,o,t,v,k,a,l,s} →
  CompleteReducibilityStatement.{u} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V))
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
    (M : (L.table G.extension).TensorCatalog A.M.rep),
    U.Assigned → StarCuspidalTrace U.J A.P S A.E.segment → A.E.Indexed →
    StandardRange (L.table G.extension) → PacketCoordinates (L.table G.extension) →
    (L.table G.extension).OrdinaryDeterminants →
    ∀ {W : Type w} [DecidableEq W]
      (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
        (starScope L G (A.domain (L.ops G.extension))))
      (Z : StarRowLabels (L := L) (G := G) (A := A) c) (C : StarChain c.X.φ₀ c.X.p₀),
    (L.table G.extension).Presents c.pres.residual →
    c.pres.residual.G.CoTempered c.pres.residual.ψ → C.CaseC →
    ∃ D : Coordinates L c C, (∀ δ, Z.Z.f δ = C.ρ ↔ δ = D.b) ∧
      TensorTraces c D.names.block ∧ D.names.flip = M.exchange ∧
      (∃ line : W → M.T, ∀ z, M.shape (D.names.block z) = (line z.1,z.2)) ∧
      Nonempty (Pair c D.names (MixedShift.replacement c.X C id rfl rfl))

#check MixedCatalogCoordinatesStatement
end Langlands.Endoscopy.CoTempered
