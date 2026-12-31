import Langlands.Endoscopy.Classification.LateBlockOrbits

/-! # Component orders of the two lower block families -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Global

namespace Langlands.Endoscopy.Classification
open GlobalPacket Packet

namespace Late

/-- The minus part in an odd orthogonal dual has even dimension. -/
def minusKind : ECR.Kind → ECR.Kind
  | .symplectic => .evenO
  | k => k

/-- Identification of the two lower block families by the actual ordered cut.
Labels may have changed under the embedding twists. -/
structure BlockPartition {E : Type} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} {k : ECR.Kind} (t : blockCuts s k) (l r : Blocks c) where
  index : l.Index ⊕ r.Index ≃ s.Index
  left : ∀ i, t.val (index (.inl i)) = 0
  right : ∀ j, t.val (index (.inr j)) = 1
  dimLeft : ∀ i, s.family.dim (index (.inl i)) = l.family.dim i
  dimRight : ∀ j, s.family.dim (index (.inr j)) = r.family.dim j

end Late

/-- The barred order for a proper cut factors into the two lower component orders. -/
def LateCutOrderStatement : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s l r : Blocks c} {k : ECR.Kind} {t : Late.blockCuts s k},
    Late.BlockPartition t l r → Late.cutOrder t =
      Nat.card (Late.components l k) * Nat.card (Late.components r (Late.minusKind k))

end Langlands.Endoscopy.Classification
