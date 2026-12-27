import Langlands.Endoscopy.Tempered.SymmetricOrbitTraceStatement

/-! # Descent of opposite-root coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open TransferFactor

set_option maxHeartbeats 700000

/-- Descend the root coefficients to the product of pair planes. The only
rank condition is the total dimension of the rational summand. -/
def SymmetricOrbitCoordinatesStatement : Prop :=
  ∀ {F K X V I : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    [AddCommGroup X] [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype I]
    (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R : I → Finset X) (α : I → X),
    (∀ i, IsGaloisRootSet ρ (R i)) → (∀ i, α i ∈ R i) →
    (∀ i, ∀ β ∈ R i, ∃ σ, ρ σ (α i) = β) →
    ∀ a : I → Kˣ, (∀ i (σ : K ≃ₐ[F] K),
      (ρ σ (α i) = α i → σ (a i : K) = a i) ∧
      (ρ σ (α i) = -α i → σ (a i : K) = -(a i : K))) →
    ∀ (E : I → IntermediateField F K) [∀ i, FiniteDimensional F (E i)],
      (∀ i (x : K), x ∈ E i ↔ ∀ σ : K ≃ₐ[F] K,
        ρ σ (α i) = α i ∨ ρ σ (α i) = -α i → σ x = x) →
      ∀ d : ∀ i, (E i)ˣ, (∀ i, ((d i : E i) : K) = (a i : K) ^ 2) →
      ∀ P : X → V →ₗ[F] K,
        (∀ i, ∀ β ∈ R i, ∀ (σ : K ≃ₐ[F] K) v, P (ρ σ β) v = σ (P β v)) →
        (∀ v, (∀ i, ∀ β ∈ R i, P β v = 0) → v = 0) →
        Module.finrank F V = ∑ i, (R i).card →
        ∃ e : V ≃ₗ[F] (∀ i, E i × E i),
          (∀ v i, P (α i) v = ((e v i).1 : K) + (a i : K) * ((e v i).2 : K) ∧
            P (-(α i)) v = ((e v i).1 : K) - (a i : K) * ((e v i).2 : K)) ∧
          ∀ i (u : E i) (c : X → K),
            (∀ σ : K ≃ₐ[F] K, c (ρ σ (α i)) = σ (u : K) ∧ c (-(ρ σ (α i))) = σ (u : K)) →
            ∀ v, ∑ β ∈ R i, c β * (P β v * P (-β) v) =
              2 * algebraMap F K (Algebra.trace F (E i)
                (u * ((e v i).1 ^ 2 - (d i : E i) * (e v i).2 ^ 2)))

end Langlands.Endoscopy.Tempered
