import Langlands.Endoscopy.Generic.SignedTorusRank
import Langlands.Endoscopy.Generic.FullTorusDiscriminant

/-! # Full torus coordinates on a signed twisted class -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered.DirectProduct

/-- A single matrix for the difference on the full torus quotient works
on the entire twisted class. Its determinant is independent of coordinates. -/
def SignedTorusCoordinatesStatement : Prop :=
  ∀ {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ) (y : GeneralLinear n E),
    let θ := glTwist σ n hσ
    (y * θ y).val.charpoly.Separable →
      ∃ L : LieQuotient F, ∀ p : GeneralLinear n E,
        let A := signedTangentAction σ hσ (p⁻¹ * y * θ p)
        FullTorusMatrix A L ∧
          ∀ M : LieQuotient F, FullTorusMatrix A M → M.difference.det = L.difference.det

end Langlands.Endoscopy.Generic
