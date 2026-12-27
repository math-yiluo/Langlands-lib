import Langlands.Endoscopy.Tempered.SymmetricRootProductStatement
import Langlands.Endoscopy.Tempered.SymmetricOrbitCoordinatesStatement

/-! # The rescaling law from geometric root coefficients -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis TransferFactor

set_option maxHeartbeats 800000

open Classical in
/-- Compare the two forms on a rational summand with the geometric expansion
along the symmetric root orbits meeting the difference of root sets. -/
def SymmetricOrbitRescalingStatement : Prop :=
  ∀ {F K X V : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsAlgClosure F K]
    [AddCommGroup X] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [TopologicalSpace V] [IsModuleTopology F V]
    (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R RH : Finset X), IsGaloisRootSet ρ R →
    ∀ A, IsADatum ρ R A → ∀ b c : X → Kˣ,
    (∀ α ∈ R, b (-α) = b α ∧ c (-α) = c α) →
    (∀ α ∈ R, ∀ σ : K ≃ₐ[F] K,
      (b (ρ σ α) : K) = σ (b α : K) ∧ (c (ρ σ α) : K) = σ (c α : K)) →
    let T := (orbits ρ (R \ RH)).filter (fun O => IsSymmetric ρ O.out)
    let U := R.filter (fun α => Quotient.mk (orbitSetoid ρ) α ∈ T)
    ∀ P : X → V →ₗ[F] K,
      (∀ α ∈ U, ∀ (σ : K ≃ₐ[F] K) v, P (ρ σ α) v = σ (P α v)) →
      (∀ v, (∀ α ∈ U, P α v = 0) → v = 0) → Module.finrank F V = U.card →
      ∀ Q q : QuadraticForm F V,
        (∀ v, 2 * algebraMap F K (Q v) = ∑ α ∈ U, (c α : K) * (P α v * P (-α) v)) →
        (∀ v, 2 * algebraMap F K (q v) = ∑ α ∈ U,
          ((c α : K) * (b α : K)) * (P α v * P (-α) v)) →
        ∀ ψ : UnitaryAdditiveCharacter F,
          RootRescaling (fun v => ψ.complex (Q v)) (fun v => ψ.complex (q v))
            (∏ O ∈ T, if IsRootNorm ρ O.out (b O.out) then 1 else -1)

end Langlands.Endoscopy.Tempered
