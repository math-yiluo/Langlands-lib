import Langlands.Endoscopy.Generic.SignedAdjointDiscriminant
import Mathlib.FieldTheory.Separable

/-! # Full torus rank of a regular signed twisted norm -/

noncomputable section
namespace Langlands.Endoscopy.Generic

/-- The square of the signed tangent action acts by the twisted norm.
For a separable norm the full torus has dimension `n [E : F]` over `F`. -/
def SignedTorusRankStatement : Prop :=
  ∀ {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ) (y : GeneralLinear n E),
    let A := signedTangentAction σ hσ y
    let N := y * glTwist σ n hσ y
    (∀ X, A (A X) = N.val * X * (N⁻¹).val) ∧
    (N.val.charpoly.Separable →
      Module.finrank F (LinearMap.ker (1 - A.toLinearMap ^ 2)) = n * Module.finrank F E)

end Langlands.Endoscopy.Generic
