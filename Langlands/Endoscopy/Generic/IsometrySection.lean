import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Units

/-! # Isometric conjugators near a long nilpotent string -/

open scoped Topology
namespace Langlands.Endoscopy.Generic
open Filter

/-- Local conjugacy by isometries of a symmetric or skew form with respect to a
continuous anti-involution, including transpose and conjugate transpose. -/
def IsometrySectionStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]
    {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Matrix ι ι F → Matrix ι ι F)
    (b : (Matrix ι ι F)ˣ) (n : ℕ) (X : Matrix ι ι F),
    Continuous σ → σ 1 = 1 → (∀ u v, σ (u*v) = σ v * σ u) → (∀ u, σ (σ u) = u) →
    (σ b.val = b.val ∨ σ b.val = -b.val) → σ X * b.val + b.val * X = 0 →
    Fintype.card ι ≤ n+2 → X ^ (n+1) = 0 → X ^ n ≠ 0 →
    ∃ a : Matrix ι ι F → (Matrix ι ι F)ˣ, Tendsto a (𝓝 X) (𝓝 1) ∧
      ∀ᶠ Y in 𝓝 X, Y ^ (n+1) = 0 → σ Y * b.val + b.val * Y = 0 →
        σ (a Y).val * b.val * (a Y).val = b.val ∧ Y * (a Y).val = (a Y).val * X

end Langlands.Endoscopy.Generic
