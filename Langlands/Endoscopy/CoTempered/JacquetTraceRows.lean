import Langlands.Endoscopy.CoTempered.StarInitialRows
import Langlands.Endoscopy.CoTempered.JacquetTarget

/-! # Matching swapped block classes and their Weil labels -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open Langlands.LocalFactor CommonClosure
open Langlands.VirtualRepresentation.Weil
open scoped Classical

universe u g r i o w t v k a l h
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K}

/-- Exchange the two special linear factors on block characters, preserve good type
and transport generators attached to corresponding blocks. -/
structure SwapTraceCatalog (d : B.Swap x) where
  swap : B.C.Block → B.C.Block
  trace : ∀ b w a z,
    Matrix.trace ((B.block x.G x.field_eq (swap b)).val ((w,a),z)).val =
      Matrix.trace ((B.block x.G x.field_eq b).val ((w,z),a)).val
  good : ∀ b, B.C.goodType (B.P x).group b → B.C.goodType (B.P x).group (swap b)
  component : ∀ j k, (B.P d.original).block k = swap ((B.P x).block j) →
    d.quotient ((B.P x).family.centralRelations.mkQ (e j)) =
      (B.P d.original).family.centralRelations.mkQ (e k)

/-- Index matching for a swap, construction of the ambient comparison of good type,
and the identification of the labels on a smaller inducing packet. -/
def JacquetTraceRowsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K},
  (∀ {x : Key K} (d : B.Swap x) (E : SwapTraceCatalog d),
    (B.P x).bad = 0 → B.Presents x → B.Presents d.original →
    LinearIndependent ℂ (fun b : B.C.Block => fun z =>
      Matrix.trace ((B.block x.G x.field_eq b).val z).val) →
    (B.P d.original).bad = 0 ∧ ∃ e : (B.P x).I ≃ (B.P d.original).I,
      ∀ j, (B.P d.original).block (e j) = E.swap ((B.P x).block j)) ∧
  (∀ {W : Type w} [DecidableEq W] {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (T : JacquetTable B W)
    (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L),
    B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) → BlockTraceCatalog B →
    (∀ x, B.Presents x) → ∀ row : B.AubertRow D.I c.key, row.Assigned D.dual →
    LinearIndependent ℂ (fun b : B.C.Block => fun z =>
      Matrix.trace ((B.block c.key.G c.key.field_eq b).val z).val) →
    SwapTraceCatalog row.swap →
    TemperedBlockLabels T.L c.blocks.basis row.swap.original c.T.field →
    (∀ j, D.I.dual (D.basis (c.ambientName j)) = D.basis (c.ambientName j)) →
    (∀ j, ¬Even (B.C.arthurDim ((B.P c.key).block j)) →
      (row.weights j).middle = {D.basis (c.ambientName j)}) →
    Function.Injective (B.packet row.swap.original).pairing →
    ∃ A : JacquetAmbient c T D, A.row = row) ∧
  (∀ {W : Type w} {L : TableLabels B W} {x : Key K} {q : B.Presentation x}
    {X : StarData.{u,g,r,i,o}} {U : StarKeyData X B q}
    (Z : JacquetTarget.{g,r,i,o,w,t,v,k,h} q L) (G : StarGoodBlocks U)
    (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup X.factors.F X.factors.E)),
    TemperedBlockLabels L basis Z.row.swap.original U.field₀ →
    (∀ j w d, Matrix.trace ((B.block q.residual.G q.residual.field_eq
      ((B.P Z.row.swap.original).block (Z.index j))).val ((w,d),1)).val =
      Matrix.trace ((B.block q.residual.G q.residual.field_eq
        ((B.P q.residual).block j)).val ((w,1),d)).val) →
    ∀ j, basis (Z.label j) = (G.block j).base)

end Langlands.Endoscopy.CoTempered
