import Langlands.Endoscopy.TransferFactor.Toral
import Mathlib.FieldTheory.Galois.Infinite

/-! # Completeness of equivariant root coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open TransferFactor

/-- Separating equivariant projections bound the rational dimension. In the
case of equality they realize all equivariant tuples, and their images span
the whole geometric coordinate space over the splitting field. -/
def GaloisRootCoordinatesStatement : Prop :=
  ∀ {F K X V : Type} [Field F] [Field K] [Algebra F K] [IsGalois F K]
    [AddCommGroup X] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R : Finset X), IsGaloisRootSet ρ R →
    ∀ P : X → V →ₗ[F] K,
      (∀ α ∈ R, ∀ (σ : K ≃ₐ[F] K) v, P (ρ σ α) v = σ (P α v)) →
      (∀ v, (∀ α ∈ R, P α v = 0) → v = 0) →
      Module.finrank F V ≤ R.card ∧
      (R.card ≤ Module.finrank F V →
        Submodule.span K (Set.range (fun (v : V) (i : R) => P i v)) = ⊤ ∧
        ∀ z : X → K, (∀ α ∈ R, ∀ σ : K ≃ₐ[F] K, z (ρ σ α) = σ (z α)) →
          ∃ v, ∀ α ∈ R, P α v = z α)

end Langlands.Endoscopy.Tempered
