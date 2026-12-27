import Langlands.Endoscopy.CoTempered.MixedOrders
import Langlands.Endoscopy.CoTempered.MixedCatalogCoordinates
import Langlands.Endoscopy.CoTempered.StarOrdinaryGood
import Langlands.Endoscopy.CoTempered.StarOrdinarySupport
import Langlands.Endoscopy.CoTempered.JacquetOriginal

/-! # Mixed orders on the assigned packet row in a common field -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter MixedKeys
open Langlands.LocalFactor CommonClosure
open scoped Classical
universe u g r i o w t v k a l s h y₁ z₁ f
namespace MixedOrderField

/-- The catalog, support and standard parameter implications for the mixed row. -/
structure Lemmas : Prop where
  coordinates : MixedCatalogCoordinatesStatement.{u,g,r,i,o,w,t,v,k,a,l,s}
  names : MixedCatalogNamesStatement.{u,g,max g r,i,o,w,t,v,k,a,l,u}
  tensor : MixedTensorNamesStatement.{u,g,max g r,i,o,w,t,v,k,a,l,u}
  signs : MixedTensorParityStatement.{u,g,max g r,i,o,w,t,v,k,a,l,u}
  keys : MixedKeysStatement.{u,g,max g r,i,o,w,t,v,k,a,l}
  index : StarSegmentIndexStatement.{u,g,r,i,o,w,t,v,k,a,l}
  inf : StarInfinitesimalStatement.{u,g,max g r,i,o,t,v,k,a,l,s}
  complete : CompleteReducibilityStatement.{u}
  good : StarOrdinaryGoodStatement.{u,g,r,i,o,w,t,v,k,a,l,s}
  support : InitialSupportStatement.{u,g,max g r,i,o,t,v,k,l}
  parity : InitialParityStatement.{u,g,max g r,i,o,t,v,k}
  lines : StarOrdinarySupportStatement.{u,g,max g r,i,o,w,t,v,k,a,l}
  weights : StarWeightSupportStatement.{u}
  rigid : StarTwistRigidityStatement.{u}
  orders : MixedOrdersStatement.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f}
  unpack : MixedUnpackingStatement.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f}
  retain : MixedRetainedStatement.{u,g,r,i,o,w,t,v,k,a,l}
  replace : MixedReplacementStatement.{w}
  initial : MixedPrefixStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h}
  embedding : MixedComponentEmbeddingFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h}
  transpose : InitialTranspositionsStatement.{g,r}
  direct : DirectSumLStatement.{u}
  matchWeil : InitialWeilMatchStatement.{u,w}
  select : MixedComponentSelectFamilyStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h}
  independent : LocalIndependenceStatement.{t,v,k,i,g,max g r,o}
end MixedOrderField

set_option maxHeartbeats 3500000 in
/-- The mixed scalar coordinates can use the chosen Weil family of the row.
The same coordinates identify the catalog exchange, the unique segment line
and both induction orders for every smaller pair. -/
def MixedOrderFieldStatement : Prop :=
  MixedOrderField.Lemmas.{u,g,r,i,o,w,t,v,k,a,l,s,h,y₁,z₁,f} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V))
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
    (M : (L.table G.extension).TensorCatalog A.M.rep),
    L.PacketInput G → U.Assigned → StarCuspidalTrace U.J A.P S A.E.segment → A.E.Indexed →
    (∀ b, BoundedOnWeil (A.E.weil b)) →
    (∀ b, (L.table G.extension).C.arthurDim b = 1 → ∃ d, A.M.Swapped b d) →
    StandardRange (L.table G.extension) → PacketCoordinates (L.table G.extension) →
    (L.table G.extension).OrdinaryDeterminants →
    ∀ {W : Type w} [DecidableEq W]
      (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
        (starScope L G (A.domain (L.ops G.extension))))
      (Z : StarRowLabels (L := L) (G := G) (A := A) c), StarPowerRow c U Z →
    ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseC →
    ∃ D : MixedScalar.Coordinates L c C,
      @MixedScalar.Coordinates.ρ.{u,g,r,i,o,w,t,v,k,a,l} V _ _ L G.extension Λ S W _
        (starScope L G (A.domain (L.ops G.extension))) c C D = c.blocks.weilFamily.rep ∧
      (∀ δ, Z.Z.f δ = C.ρ ↔ δ = D.b) ∧ TensorTraces c D.names.block ∧ D.names.flip = M.exchange ∧
      (∃ line : W → M.T, ∀ z, M.shape (D.names.block z) = (line z.1,z.2)) ∧
      Nonempty (Pair c D.names (MixedShift.replacement c.X C id rfl rfl)) ∧
      ∀ P : Pair c D.names (MixedShift.replacement c.X C id rfl rfl),
        MixedOrders.Results.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} (A := D) P c.blocks.weilFamily

#check MixedOrderFieldStatement
end Langlands.Endoscopy.CoTempered
