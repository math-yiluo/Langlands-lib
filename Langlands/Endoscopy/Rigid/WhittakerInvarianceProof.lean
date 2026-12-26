import Langlands.Endoscopy.Rigid.WhittakerFactorStatement
import Langlands.Endoscopy.Rigid.TransferFactorInvarianceProof

/-! # Proof: the factor (5.10) is invariant under conjugation and isomorphisms of rigid inner twists

Kaletha, *Rigid inner forms of real and p-adic groups* (2016), Proposition 5.6, invariance part,
for the factor (5.10). -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

universe u

/-- Kaletha 2016, Proposition 5.6 for (5.10), invariance: a value of (5.10) at `(γ, δ')` is a
value at `(γ, x δ' x⁻¹)` for `x ∈ G'(F)` and, for an isomorphism `(f, g) : (ψ₁, z₁) → (ψ₂, z₂)`
of rigid inner twists, a value for `(ψ₂, z₂)` at `(γ, f(δ'))`. -/
theorem rigidWhittakerInvariance : RigidWhittakerInvarianceStatement.{u} := by
  intro F K _ _ _ _ _ _ W iotaT hsurj XG _ _ hXG dG XH _ _ _ hXH dH ℓ s Δ gH w
  refine ⟨fun t δ' x ⟨a, b, h, hw⟩ => ⟨a, b, ?_, hw⟩, fun t₁ t₂ e δ' ⟨a, b, h, hw⟩ =>
    ⟨a, b, ?_, hw⟩⟩
  · exact isRigidFactorTerms_conj_rational iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' x a b h
  · exact isRigidFactorTerms_iso iotaT hsurj XG hXG dG XH hXH dH ℓ s t₁ t₂ e Δ gH δ' a b h

end Langlands.Endoscopy.Rigid
