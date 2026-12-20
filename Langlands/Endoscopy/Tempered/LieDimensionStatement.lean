import Langlands.Endoscopy.Tempered.SplitTraceStatement
import Langlands.Endoscopy.Tempered.EvenTraceStatement
import Langlands.Endoscopy.Tempered.UnitaryTraceStatement

namespace Langlands.Endoscopy.Tempered

/-- Lower bounds for dimensions of the four matrix Lie algebras. -/
def LieDimensionStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F],
    (∀ n, n * (2 * n + 1) ≤ Module.finrank F (SplitBC.lieSpace .sp n F)) ∧
    (∀ n, n * (2 * n + 1) ≤ Module.finrank F (SplitBC.lieSpace .oddSO n F)) ∧
    (∀ (m : ℕ) (d : Fˣ), (m + 1) * (2 * m + 1) ≤ Module.finrank F (EvenOrthogonal.lieSpace m d)) ∧
    ∀ (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ),
      n * n ≤ Module.finrank F (UnitaryRegular.lieSpace a n)

end Langlands.Endoscopy.Tempered
