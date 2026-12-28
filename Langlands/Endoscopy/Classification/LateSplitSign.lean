import Langlands.Endoscopy.Classification.LateArthurShift

/-! # The block sign on an endoscopic partition -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Langlands.Endoscopy.Classification
open GlobalPacket Packet Langlands.Global

universe e

namespace Late
variable {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} (R : PairFactors s)

/-- The extra root-number input for distinct blocks of odd Arthur length. -/
def OddPairs : Prop := ∀ i j : s.Index, i ≠ j → ¬ Even (i.val.n : ℕ) →
    ¬ Even (j.val.n : ℕ) → R.root i j = 1

/-- Sum of the two Arthur parities of the partition, using only pairs in the
same part and the original weights there. -/
def splitParity (t : A s.Index) : ZMod 2 :=
  ∑ i, ∑ j, if t i = t j then arthurVector s i * R.weight i j else 0

end Late

/-- For any representative of an endoscopic element the internal sign is the
ambient character at the translate by the Arthur element. -/
def LateSplitSignStatement : Prop :=
  ∀ {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} (R : PairFactors s) (h : R.Signs), Late.OddPairs R →
    ∀ (k : ECR.Kind) (x : Late.components s k) (t : A s.Index),
      s.family.centralRelations.mkQ t = x.val →
      parityCharacter (Late.splitParity R t) = h.epsilon (Late.arthur s k + x).val

end Langlands.Endoscopy.Classification
