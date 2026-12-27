import Langlands.Endoscopy.TransferFactor.Toral
import Mathlib.RingTheory.Trace.Basic

/-! # Traces from the field of an unordered root pair -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open TransferFactor

/-- The two signs of a root give disjoint copies of the embeddings after fixing
one lift per embedding. Equality of dimensions then computes the root sum. -/
def SymmetricOrbitTraceStatement : Prop :=
  ∀ {F K X : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    [AddCommGroup X] (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R : Finset X),
    IsGaloisRootSet ρ R → ∀ α ∈ R, α ≠ -α →
    ∀ (E : IntermediateField F K) [FiniteDimensional F E],
      (∀ (x : E) (σ : K ≃ₐ[F] K), ρ σ α = α ∨ ρ σ α = -α → σ (x : K) = x) →
      2 * Module.finrank F E ≤ R.card ∧
      (R.card ≤ 2 * Module.finrank F E → ∀ (x : E) (f : X → K),
        (∀ σ : K ≃ₐ[F] K, f (ρ σ α) = σ (x : K) ∧ f (-(ρ σ α)) = σ (x : K)) →
        ∑ β ∈ R, f β = 2 * algebraMap F K (Algebra.trace F E x))

end Langlands.Endoscopy.Tempered
