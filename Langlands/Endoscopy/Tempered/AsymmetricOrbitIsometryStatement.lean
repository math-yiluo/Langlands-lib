import Langlands.Endoscopy.Tempered.GaloisRootCoordinatesStatement
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! # Changing the coefficients of asymmetric root pairs -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open TransferFactor

/-- When no root is conjugate to its negative, the change of coefficients
is implemented by a rational automorphism, scaling one orbit per pair. -/
def AsymmetricOrbitIsometryStatement : Prop :=
  ∀ {F K X V : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsGalois F K]
    [AddCommGroup X] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R : Finset X), IsGaloisRootSet ρ R →
    (∀ α ∈ R, ¬ IsSymmetric ρ α) →
    ∀ b : X → Kˣ, (∀ α ∈ R, b (-α) = b α) →
      (∀ α ∈ R, ∀ σ : K ≃ₐ[F] K, (b (ρ σ α) : K) = σ (b α : K)) →
    ∀ P : X → V →ₗ[F] K,
      (∀ α ∈ R, ∀ (σ : K ≃ₐ[F] K) v, P (ρ σ α) v = σ (P α v)) →
      (∀ v, (∀ α ∈ R, P α v = 0) → v = 0) → Module.finrank F V = R.card →
      ∃ e : V ≃ₗ[F] V,
        (∀ α ∈ R, ∀ v, P α (e v) * P (-α) (e v) = (b α : K) * (P α v * P (-α) v)) ∧
        ∀ (c : X → K) (Q q : QuadraticForm F V),
          (∀ v, 2 * algebraMap F K (Q v) = ∑ α ∈ R, c α * (P α v * P (-α) v)) →
          (∀ v, 2 * algebraMap F K (q v) = ∑ α ∈ R,
            (c α * (b α : K)) * (P α v * P (-α) v)) → ∀ v, Q (e v) = q v

end Langlands.Endoscopy.Tempered
