import Langlands.Stabilization.Coefficient.EvenGLCentres

/-! # The twisted general linear coefficient for the simple symplectic dual -/

namespace Langlands.Stabilization.Coefficient

/-- Existence and evaluation in a given matrix dimension. -/
def PinnedGLValues (n : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∃ (R : SimpleTwist (Gal(AlgebraicClosure F/F)) n) (A : GlobalData F R.D),
      IsPinnedGL R ∧ EvenGLCoordinates R A) ∧
    ∀ R : SimpleTwist (Gal(AlgebraicClosure F/F)) n, IsPinnedGL R →
      ∀ A : GlobalData F R.D, EvenGLCoordinates R A → SimpleValues R A

/-- All positive even dimensions, with explicit specializations to two and four. -/
def EvenGLCoefficientStatement : Prop :=
  (∀ n : ℕ, 0 < n → Even n → PinnedGLValues n) ∧ PinnedGLValues 2 ∧ PinnedGLValues 4

end Langlands.Stabilization.Coefficient
