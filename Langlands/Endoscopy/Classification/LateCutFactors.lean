import Langlands.Endoscopy.Classification.LateCutOrder

/-! # Component orders and signs at a direct sum of transported parameters -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Global Langlands.Endoscopy.Parameter.GlobalGL

namespace Langlands.Endoscopy.Classification
open GlobalPacket Packet
universe u

namespace Late
variable {E : Type} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s l : Blocks c} {k : ECR.Kind} {A : CuspidalData.{u}}

/-- Locate one side by the embedded cuspidal labels and Arthur lengths.
Only off-diagonal pair factors within that side are compared. -/
structure CutSide (t : blockCuts s k) (a : ZMod 2) (j j' : CuspidalEmbedding c A)
    (R : PairFactors s) (T : PairFactors l) : Prop where
  marked : ∀ (i : l.Index) (x : s.Index), j.block x.val = j'.block i.val → t.val x = a
  roots : ∀ (i i' : l.Index) (x x' : s.Index), i ≠ i' →
    j.block x.val = j'.block i.val → j.block x'.val = j'.block i'.val → R.root x x' = T.root i i'

/-- The sign of a lower stable term at its own Arthur element. -/
def blockSign (R : PairFactors s) : ℂ := parityCharacter (R.form (arthurVector s))

end Late

/-- Direct sum of the embedded labels and agreement of the pair factors
on each piece give the two multiplicative identities for a product lift. -/
def LateCutFactorsStatement : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s l r : Blocks c} {k : ECR.Kind} {t : Late.blockCuts s k}
    {A : CuspidalData.{u}} {j j₁ j₂ : Late.CuspidalEmbedding c A}
    {R : PairFactors s} {L : PairFactors l} {M : PairFactors r},
    s.sum.map j.block = l.sum.map j₁.block + r.sum.map j₂.block →
    Late.CutSide t 0 j j₁ R L → Late.CutSide t 1 j j₂ R M →
    Late.cutOrder t = Nat.card (Late.components l k) * Nat.card (Late.components r (Late.minusKind k)) ∧
    parityCharacter (Late.splitParity R t.val) = Late.blockSign L * Late.blockSign M

end Langlands.Endoscopy.Classification
