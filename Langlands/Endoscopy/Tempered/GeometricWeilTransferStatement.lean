import Langlands.Endoscopy.Tempered.WeilTransferStatement
import Langlands.Endoscopy.TransferFactor.Toral

/-! # The regular transfer coefficient from geometric root expansions -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis TransferFactor Theta

set_option maxHeartbeats 1200000

open Classical in
/-- The symmetric-orbit signs cancel the change of the first factor for
nested root sets with synchronized coefficients on the common roots. -/
def GeometricWeilTransferStatement : Prop :=
  ∀ {F K X : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsAlgClosure F K]
    [AddCommGroup X] (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R RH : Finset X),
    IsGaloisRootSet ρ R → IsGaloisRootSet ρ RH → RH ⊆ R → ∀ A, IsADatum ρ R A →
    ∀ b : X → Kˣ, (∀ α ∈ R, b (-α) = b α) →
    (∀ α ∈ R, ∀ σ : K ≃ₐ[F] K, (b (ρ σ α) : K) = σ (b α : K)) →
    let expansion := fun (B : Finset X) {W : Type} [AddCommGroup W] [Module F W]
        [FiniteDimensional F W] (Q q : QuadraticForm F W) =>
      ∃ (c : X → Kˣ) (P : X → W →ₗ[F] K), (∀ α ∈ B, c (-α) = c α) ∧
        (∀ α ∈ B, ∀ σ : K ≃ₐ[F] K, (c (ρ σ α) : K) = σ (c α : K)) ∧
        (∀ α ∈ B, ∀ (σ : K ≃ₐ[F] K) v, P (ρ σ α) v = σ (P α v)) ∧
        (∀ v, (∀ α ∈ B, P α v = 0) → v = 0) ∧ Module.finrank F W = B.card ∧
        (∀ v, 2 * algebraMap F K (Q v) = ∑ α ∈ B, (c α : K) * (P α v * P (-α) v)) ∧
        (∀ v, 2 * algebraMap F K (q v) = ∑ α ∈ B,
          ((c α : K) * (b α : K)) * (P α v * P (-α) v))
    ∀ (ψ : UnitaryAdditiveCharacter F) {V V' S U U' : Type}
      [AddCommGroup V] [Module F V] [FiniteDimensional F V] [TopologicalSpace V]
      [IsModuleTopology F V]
      [AddCommGroup V'] [Module F V'] [FiniteDimensional F V'] [TopologicalSpace V']
      [IsModuleTopology F V']
      [AddCommGroup S] [Module F S] [FiniteDimensional F S] [TopologicalSpace S]
      [IsModuleTopology F S]
      [AddCommGroup U] [Module F U] [FiniteDimensional F U] [TopologicalSpace U]
      [IsModuleTopology F U]
      [AddCommGroup U'] [Module F U'] [FiniteDimensional F U'] [TopologicalSpace U']
      [IsModuleTopology F U']
      (β : LinearMap.BilinForm F V) (β' : LinearMap.BilinForm F V')
      (qS : QuadraticForm F S) (q Q : QuadraticForm F U) (q' Q' : QuadraticForm F U')
      (e : V ≃ₗ[F] S × U) (e' : V' ≃ₗ[F] S × U'),
      qS.polarBilin.SeparatingLeft →
      (∀ x, β x x / 2 = qS (e x).1 + q (e x).2) →
      (∀ x, β' x x / 2 = qS (e' x).1 + q' (e' x).2) →
      expansion R Q q → expansion RH Q' q' →
      let extra : ℤˣ := ∏ O ∈ (orbits ρ (R \ RH)).filter (fun O => IsSymmetric ρ O.out),
        if IsRootNorm ρ O.out (b O.out) then 1 else -1
      ∀ (εS εT εT' : UnitaryAdditiveCharacter F → ℂˣ) (I I₀ w : ℂˣ),
        (I₀ : ℂ) = (I : ℂ) * ((extra : ℤ) : ℂ) →
        let Δw := (εT ψ : ℂ) / (εT' ψ : ℂ) * (((I * w)⁻¹ : ℂˣ) : ℂ)
        let Δopp := (((I₀ * w)⁻¹ : ℂˣ) : ℂ)
        let γ := weilIndex (fun x => ψ.complex (Q x))
        let γ' := weilIndex (fun x => ψ.complex (Q' x))
        let C := fourierTransferFactor ψ β β' * normalizedNilpotentFactor Δw Δopp 1
        C = γ / γ' * ((εT ψ : ℂ) / (εT' ψ : ℂ)) ∧
          (γ = (εS ψ : ℂ) / (εT ψ : ℂ) → γ' = (εS ψ : ℂ) / (εT' ψ : ℂ) → C = 1)

end Langlands.Endoscopy.Tempered
