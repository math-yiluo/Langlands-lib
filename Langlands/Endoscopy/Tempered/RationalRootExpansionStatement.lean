import Langlands.Endoscopy.Tempered.RationalRootSpace
import Mathlib.FieldTheory.Galois.Infinite

/-! # Simultaneous rational root expansions on the common lattice -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open TransferFactor

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 200000

/-- Derive the dimension and both expansions from the geometric Lie data.
The same coordinates apply to any realizations of the three intrinsic values. -/
def RationalRootExpansionStatement : Prop :=
  ∀ {F K X W : Type} [Field F] [Field K] [CharZero K] [Algebra F K] [IsGalois F K]
    [AddCommGroup X] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R : Finset X), IsGaloisRootSet ρ R →
    ∀ M : RationalRootSpace ρ R W,
      Module.finrank F W = R.card ∧ (∃! Q, M.Canonical Q) ∧ (∃! q, M.Restriction q) ∧
      (∃ b, M.Lengths b) ∧
      ∃ (c : X → Kˣ) (P : X → W →ₗ[F] K), (∀ α ∈ R, c (-α) = c α) ∧
        (∀ α ∈ R, ∀ σ : K ≃ₐ[F] K, (c (ρ σ α) : K) = σ (c α : K)) ∧
        (∀ α ∈ R, ∀ (σ : K ≃ₐ[F] K) v, P (ρ σ α) v = σ (P α v)) ∧
        (∀ v, (∀ α ∈ R, P α v = 0) → v = 0) ∧
        ∀ Q q b, M.Canonical Q → M.Restriction q → M.Lengths b →
          (∀ α ∈ R, b (-α) = b α) ∧
          (∀ α ∈ R, ∀ σ : K ≃ₐ[F] K, (b (ρ σ α) : K) = σ (b α : K)) ∧
          (∀ v, 2 * algebraMap F K (Q v) = ∑ α ∈ R, (c α : K) * (P α v * P (-α) v)) ∧
          ∀ v, 2 * algebraMap F K (q v) = ∑ α ∈ R,
            ((c α : K) * (b α : K)) * (P α v * P (-α) v)

end Langlands.Endoscopy.Tempered
