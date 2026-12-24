import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # The two-block obstruction to unrestricted Levi correspondence -/

namespace Langlands.Endoscopy.MW
open Matrix

universe u

namespace BlockCorrespondence

/-- The standard block subgroup of type `(2,1)` in three dimensions. -/
def Block {F : Type u} [Field F] (g : GeneralLinearGroup (Fin 3) F) : Prop :=
  g.val 0 2 = 0 ∧ g.val 1 2 = 0 ∧ g.val 2 0 = 0 ∧ g.val 2 1 = 0

/-- Diagonality in the standard basis. -/
def Diag {F : Type u} [Field F] (g : GeneralLinearGroup (Fin 3) F) : Prop :=
  ∀ i j, i ≠ j → g.val i j = 0

end BlockCorrespondence

open BlockCorrespondence

/-- The identity endoscopic datum of the standard `(2,1)` Levi in `GL₃`.
Ambient conjugacy can exceed matching up to the Levi normalizer, and
strong regularity in the Levi need not persist in the ambient group. -/
def BlockCorrespondenceStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F],
    ∃ (M : Subgroup (GeneralLinearGroup (Fin 3) F)) (δ γ ε : GeneralLinearGroup (Fin 3) F),
      (∀ x, x ∈ M ↔ Block x) ∧ Subgroup.normalizer (M : Set _) = M ∧
      δ.val = diagonal ![1, 2, 3] ∧ γ.val = diagonal ![1, 3, 2] ∧ ε.val = diagonal ![1, 2, 2] ∧
      δ ∈ M ∧ γ ∈ M ∧ ε ∈ M ∧
      (∀ x, x * δ = δ * x ↔ Diag x) ∧ (∀ x, x * γ = γ * x ↔ Diag x) ∧
      (∃ x, x * γ * x⁻¹ = δ) ∧
      (∀ n ∈ Subgroup.normalizer (M : Set _), ∀ m ∈ M, m * (n * γ * n⁻¹) * m⁻¹ ≠ δ) ∧
      (∀ x ∈ M, x * ε = ε * x ↔ Diag x) ∧
      ∃ x y, x * ε = ε * x ∧ y * ε = ε * y ∧ x * y ≠ y * x

end Langlands.Endoscopy.MW
