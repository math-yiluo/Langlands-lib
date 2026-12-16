import Langlands.Ngo.LinearSpringer.DiagonalEvaluation
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! # The root discriminant of `GL_r` and the discriminant of the characteristic polynomial -/

universe u v

namespace Langlands.Ngo.LinearSpringer

/-- For `GL_r`, the discriminant function `D`, the product of all roots, takes at the diagonal
matrix with entries `z` the value `∏_{i ≠ j} (z_i - z_j)`, which is
`(-1)^{r(r-1)/2}` times the discriminant of the characteristic polynomial `∏ (X - z_i)`. -/
def RootDiscriminantStatement : Prop :=
  ∀ (k : Type u) [Field k] (r : ℕ) (S : Type v) [Field S] (z : Fin r → S),
    diagonalEvaluation k r z
        (rootDiscriminant S (GroupScheme.GeneralLinear.rootDatum (Fin r) k)).val =
      ∏ i, ∏ j ∈ ({i}ᶜ : Finset (Fin r)), (z i - z j) ∧
    diagonalEvaluation k r z
        (rootDiscriminant S (GroupScheme.GeneralLinear.rootDatum (Fin r) k)).val =
      (-1) ^ (r * (r - 1) / 2) *
        (∏ i, (Polynomial.X - Polynomial.C (z i))).discr

end Langlands.Ngo.LinearSpringer
