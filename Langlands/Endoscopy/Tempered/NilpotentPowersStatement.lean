import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Regular nilpotent powers and the additional even orthogonal direction -/

noncomputable section
namespace Langlands.Endoscopy.Tempered

universe u v

/-- A chain of length `n+1` gives a rank bound and independent powers.
For even `n` the odd powers admit one more direction annihilated modulo scalars. -/
def NilpotentPowersStatement : Prop :=
  ∀ {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι K) (n : ℕ), X ^ (n+1) = 0 → X ^ n ≠ 0 →
    n ≤ X.rank ∧ LinearIndependent K (fun j : Fin (n+1) => X ^ j.val) ∧
    ∀ (m : ℕ), n = 2*m → ∀ (Z : Matrix ι ι K) (c : K), Z ≠ 0 →
      Z * X = c • (1 : Matrix ι ι K) →
      LinearIndependent K (fun j : Option (Fin m) =>
        j.elim Z (fun i => X ^ (2*i.val + 1)))

end Langlands.Endoscopy.Tempered
