import Langlands.Endoscopy.Generic.SignedShift
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! # Fixed and moving triangular coordinates for the signed twist -/

noncomputable section
namespace Langlands.Endoscopy.Generic

variable {F E : Type} [Field F] [Field E] [Algebra F E]

/-- Fixed infinitesimal directions for the differential of the signed twist. -/
def signedFixed (σ : E ≃ₐ[F] E) (n : ℕ) :=
  LinearMap.ker (signedAdjoint σ n + LinearMap.id)

/-- Strictly upper moving directions. -/
def signedMovingUpper (σ : E ≃ₐ[F] E) (n : ℕ) :=
  LinearMap.ker (signedAdjoint σ n - LinearMap.id) ⊓
    LinearMap.ker (strictUpperProjection F E n - LinearMap.id)

/-- Lower triangular moving directions, including the moving diagonal. -/
def signedMovingLower (σ : E ≃ₐ[F] E) (n : ℕ) :=
  LinearMap.ker (signedAdjoint σ n - LinearMap.id) ⊓
    LinearMap.ker (strictUpperProjection F E n)

/-- Simultaneous coordinates for the signed adjoint and the triangular
projection. The moving lower dimension dominates the moving upper dimension. -/
def SignedSplittingStatement : Prop :=
  ∀ {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (σ : L ≃ₐ[K] L) (_hσ : σ * σ = 1) (n : ℕ),
    let X := signedMovingUpper σ (n+1)
    let Y := signedMovingLower σ (n+1)
    let T := signedFixed σ (n+1)
    let S := signedAdjoint σ (n+1)
    let P := strictUpperProjection K L (n+1)
    Module.finrank K X ≤ Module.finrank K Y ∧
    ∃ (i : ((X × Y) × T) ≃ₗ[K] Matrix (Fin (n+1)) (Fin (n+1)) L) (q : Module.End K T) (z : T),
      (∀ y, i y = y.1.1.val + y.1.2.val + y.2.val) ∧
      (∀ y, S (i y) = -i (-y.1,y.2)) ∧
      (∀ y, i ((y.1.1,0),q y.2) = P (i y)) ∧ i (0,z) = oppositeUnitShift (n+1) L

end Langlands.Endoscopy.Generic
