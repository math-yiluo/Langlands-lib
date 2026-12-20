import Langlands.Endoscopy.CoTempered.JacquetSwap

/-! # Reading the tempered parameter and its pairing on the packet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open scoped Classical

universe u g r i o w t v k l
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {W : Type w} {X : StarCaseData.{u,g,r,i,o,w} W} {T : StarKeyData X.D B p}

/-- The catalog exchanges the two special linear factors, keeping good parity.
Names on the tempered side are compatible with the chosen Weil coordinates. -/
structure StarExchange (U : StarCaseRealization X T) (L : TableLabels B W)
    (d : B.Swap p.residual) where
  swap : Equiv.Perm B.C.Block
  trace : ∀ b w a z,
    Matrix.trace ((B.block p.residual.G p.residual.field_eq (swap b)).val ((w,a),z)).val =
      Matrix.trace ((B.block p.residual.G p.residual.field_eq b).val ((w,z),a)).val
  good : ∀ b, B.C.goodType (B.P p.residual).group b → B.C.goodType (B.P p.residual).group (swap b)
  name : B.C.Block → W × ℕ
  reads : ∀ j, L.label d.original j = name ((B.P d.original).block j)
  weil : ∀ j, name (swap ((B.P p.residual).block j)) =
    (U.label j, B.C.arthurDim ((B.P p.residual).block j))
  component : ∀ j k, (B.P d.original).block k = swap ((B.P p.residual).block j) →
    d.quotient ((B.P p.residual).family.centralRelations.mkQ (e j)) =
      (B.P d.original).family.centralRelations.mkQ (e k)

/-- Construct the comparison used by Lemmas 7.1.2 and 7.2.3 from the
block characters of the two presentations and the assignment of the row. -/
def StarSwapStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {W : Type w} {X : StarCaseData.{u,g,r,i,o,w} W} {T : StarKeyData X.D B p}
    (U : StarCaseRealization X T) (L : TableLabels B W)
    {R : InfinitesimalData.{t,v,k,l} B.C} (A : B.AubertRow R p.residual) (J : B.Duality),
    A.Assigned J → B.Presents p.residual → B.Presents A.swap.original →
    LinearIndependent ℂ (fun b : B.C.Block => fun z =>
      Matrix.trace ((B.block p.residual.G p.residual.field_eq b).val z).val) →
    StarExchange U L A.swap →
    ∀ (basis : W ↪ R.Class), (∀ j, R.dual (basis (U.label j)) = basis (U.label j)) →
      (∀ j, ¬Even (B.C.arthurDim ((B.P p.residual).block j)) →
        (A.weights j).middle = {basis (U.label j)}) →
      ∃ D : JacquetSwap.{u,g,r,i,o,w,t,v,k,l} U L,
        D.I = R ∧ HEq D.row A ∧ D.dual = J ∧ D.occ.key = A.swap.original ∧
        B.Y.group D.occ.code.1 = X.D.inducing.group ∧
        HEq ((B.Y.group D.occ.code.1).model (J.dual _ D.occ.code.2)) X.D.π₀

end Langlands.Endoscopy.CoTempered
