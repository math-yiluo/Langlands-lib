import Langlands.Stabilization.Coefficient.EvenGLFixed

/-! # Simple twisted endoscopy with symplectic dual -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Parameter Shimura.KottwitzDual Matrix

/-- The split extension with Arthur's pinned involution, before doubling. -/
def IsPinnedGL {W : Type*} [Group W] [TopologicalSpace W] {n : ℕ}
    (R : SimpleTwist W n) : Prop :=
  R.base = ⊤ ∧ ∀ g, R.θ g = twist n ℂ g

/-- The datum of the twist itself, its symplectic dual, and its fixed centres. -/
def EvenGLDatumStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n → Even n →
    (∃ R : SimpleTwist (Gal(AlgebraicClosure F/F)) n, IsPinnedGL R) ∧
    ∀ R : SimpleTwist (Gal(AlgebraicClosure F/F)) n, IsPinnedGL R →
      (∀ g σ, (g, σ) ∈ R.D.group ↔ ∃ x ∈ pinnedSymplectic n, Doubling.graph R.θ x = g) ∧
      SimpleGeometry R ∧ center R.L.toMatrixLGroup = fixedG R.L ∧ centreH R.D = fixedH R.D ∧
      (∀ g, g ∈ fixedG R.L ↔ ∃ z : ℂˣ, g = Doubling.graph R.θ (GeneralLinearGroup.scalar (Fin n) z)) ∧
      (∀ g, g ∈ fixedH R.D ↔ g = 1 ∨ g = Doubling.graph R.θ (-1))

end Langlands.Stabilization.Coefficient
