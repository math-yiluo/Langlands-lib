import Langlands.Stabilization.StandardModel.MatrixTorusConjugacy

/-! # Simultaneous normal coordinates for a matrix torus -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Parameter Langlands.Stabilization.StandardModel

/-- Internal conjugation makes all elements of the torus normal. In these
coordinates every subset of the torus has a star-stable commutant. -/
def StarTorusStatement : Prop :=
  ∀ {n : ℕ} (H T : Subgroup (ComplexGL n)), Algebraic H → (∀ g ∈ H, star g ∈ H) →
    IsMatrixTorus T → T ≤ H →
    ∃ a ∈ H, ∀ t ∈ T, IsStarNormal (a⁻¹ * t * a).val ∧
      ∀ g : ComplexGL n, Commute g (a⁻¹ * t * a) → Commute (star g) (a⁻¹ * t * a)

end Langlands.Endoscopy.MW
