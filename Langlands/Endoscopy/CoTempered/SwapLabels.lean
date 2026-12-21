import Langlands.Endoscopy.Classification.LocalSystem

/-! # Reindexing good occurrences under exchange of the two special linear factors -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter

universe u v w i g r o

/-- The block operation exchanges the two special linear arguments of the
character and takes good labels to good labels. -/
structure ExchangesAt {V : Type u} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) (s : Equiv.Perm B.C.Block) : Prop where
  trace : ∀ b w a z, Matrix.trace ((B.block x.G x.field_eq (s b)).val ((w,a),z)).val =
    Matrix.trace ((B.block x.G x.field_eq b).val ((w,z),a)).val
  good : ∀ b, B.C.goodType (B.P x).group b → B.C.goodType (B.P x).group (s b)

/-- Reindex the whole good family, including repeated labels and allowing
nonempty bad parts, before choosing an isomorphism on component groups. -/
def SwapLabelsStatement : Prop :=
  ∀ {V : Type u} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (x : Key K) (φ : x.G.Param)
    (s : Equiv.Perm B.C.Block),
    let y : Key K := ⟨x.G, x.field_eq, φ⟩
    swapClass φ.val = x.ψ.val → B.Presents x → B.Presents y → ExchangesAt B x s →
    LinearIndependent ℂ (fun b : B.C.Block => fun z =>
      Matrix.trace ((B.block x.G x.field_eq b).val z).val) →
    Function.Involutive s ∧ (∀ b, B.C.dim (s b) = B.C.dim b) ∧
    (B.P x).blocks.map s = (B.P y).blocks ∧
    ∃ e : (B.P x).I ≃ (B.P y).I,
      (∀ j, (B.P y).block (e j) = s ((B.P x).block j)) ∧
      (∀ j k, (B.P x).family.iso.r j k ↔ (B.P y).family.iso.r (e j) (e k)) ∧
      ∀ j, (B.P x).family.dim j = (B.P y).family.dim (e j)

end Langlands.Endoscopy.CoTempered
