import Langlands.Endoscopy.Classical.TitsLevi
import Langlands.Endoscopy.Classical.TitsPinning

/-! # The final coordinate of the returning sum for extended Levis -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits

/-- For composable full relative actions on an extended type D Levi, the
returning coroots are stable under the last sign change and their sum has
zero last coordinate. -/
def EvenExtendedDefectStatement : Prop :=
  ∀ {n : ℕ} {L M N : Levi .even n} {a b : Signed n},
    L.FullRelative M a → M.FullRelative N b → L.extended = true →
    (returning .even a b).image (swapLast n).act = returning .even a b ∧
    ∀ i : Fin n, i.val + 1 = n → defect .even a b i = 0

end Langlands.Endoscopy.GenericIntertwining
