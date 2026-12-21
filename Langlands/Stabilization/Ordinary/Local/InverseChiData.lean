import Langlands.Endoscopy.TransferFactor.Toral

/-! # Inverse χ-data for the second transfer factor -/

open Langlands.Endoscopy.TransferFactor

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

/-- The inverse χ-data in Arthur III, Lemma 6.2, with nonvanishing at
regular points for the passage from absolute to relative factors. -/
def InverseChiDataStatement : Prop :=
  ∀ (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K] [TopologicalSpace K]
    (X : Type w) [AddCommGroup X] (ρ : Representation ℤ (K ≃ₐ[F] K) X)
    (R RH : Finset X), IsGaloisRootSet ρ R →
    ∀ (χ : X → Kˣ → ℂˣ), IsChiDatum ρ R χ → IsContinuousChiDatum ρ R χ →
      IsChiDatum ρ R χ⁻¹ ∧ IsContinuousChiDatum ρ R χ⁻¹ ∧
      ∀ (a : X → Kˣ) (γ : Multiplicative X →* Kˣ),
        deltaII ρ R RH a χ⁻¹ γ = (deltaII ρ R RH a χ γ)⁻¹ ∧
        ((∀ α ∈ R, rootValue γ α ≠ 1) →
          deltaII ρ R RH a χ γ * deltaII ρ R RH a χ⁻¹ γ = 1)

end Langlands.Stabilization.Ordinary.Local
