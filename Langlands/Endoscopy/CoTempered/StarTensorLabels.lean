import Langlands.Endoscopy.CoTempered.StarTableQuotient

/-! # When two labels describe the same Levi constituent -/

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear StarTableQuotient
universe t v k i g r o u

/-- Equivalence of the two pulled-back tensors detects both the general linear
isomorphism class and the residual table label. -/
def StarTensorLabelsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H H' : B.C.G} {n : ℕ} (L : TableLevi B E H H' n)
    (ρ ρ' : SmoothRep.{0,u,r} ℂ (GeneralLinear n E)), ρ.IsIrreducible → ρ'.IsIrreducible →
    ∀ (σ τ : B.S.Irr H'),
      Nonempty ((tensor L ρ ((B.Y.group H').model σ)).Equiv
        (tensor L ρ' ((B.Y.group H').model τ))) ↔
      Nonempty (ρ.representation.Equiv ρ'.representation) ∧ σ = τ

end Langlands.Endoscopy.CoTempered
