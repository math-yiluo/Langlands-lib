import Langlands.Representation.Archimedean.DolbeaultComplex

/-!
# `Ω_𝔨 + Z` acts by zero on `Λ^q 𝔭⁻`

For a pair `(𝔤, K)` with a Hermitian grading (`HermitianGrading`) and symmetric `𝔤`-invariant
Casimir data `Σᵢ aᵢ ⊗ bᵢ`, this file states `MinusWedgeCasimirAnnihilationStatement`: the element
`Ω_𝔨 + Z` of `U(𝔨)`, acting on `Λ^q 𝔭⁻` through the adjoint action of `𝔨`, acts by zero, written
dually on alternating maps with `argumentDerivation`.

This file states the result and does not prove it. See `MinusWedgeCasimirAnnihilationStatement.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uL uM uι

/-- **`Ω_𝔨 + Z` acts by zero on `Λ^q 𝔭⁻`.** For symmetric `𝔤`-invariant Casimir data
`Σᵢ aᵢ ⊗ bᵢ`, every alternating map `f : (𝔭⁻)^q → M` satisfies `f((Ω_𝔨 + Z) · ω) = 0`, where
`Ω_𝔨 = Σᵢ pr₀(aᵢ) pr₀(bᵢ) ∈ U(𝔨)` and `Z = Σᵢ [pr₊(aᵢ), pr₋(bᵢ)] ∈ 𝔨` act on `Λ^q 𝔭⁻` through the
adjoint action of `𝔨` by derivations. In terms of `argumentDerivation`,
`Σᵢ pr₀(bᵢ) ⋆ (pr₀(aᵢ) ⋆ f) + Z ⋆ f = 0`. -/
def MinusWedgeCasimirAnnihilationStatement : Prop :=
  ∀ {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
    {P : HarishChandraPair K L} (G : HermitianGrading P) {ι : Type uι} [Fintype ι]
    {a b : ι → L},
    (∑ i, a i ⊗ₜ[ℂ] b i = ∑ i, b i ⊗ₜ[ℂ] a i) →
    (∀ x : L, ∑ i, (⁅x, a i⁆ ⊗ₜ[ℂ] b i + a i ⊗ₜ[ℂ] ⁅x, b i⁆) = 0) →
    ∀ {M : Type uM} [AddCommGroup M] [Module ℂ M] (q : ℕ) (f : G.minus [⋀^Fin q]→ₗ[ℂ] M)
      (Y : Fin q → G.minus),
      ∑ i, argumentDerivation (G.minusBracket (G.kFamily b i))
          (argumentDerivation (G.minusBracket (G.kFamily a i)) ⇑f) Y +
        argumentDerivation (G.minusBracket (G.casimirBracket a b)) ⇑f Y = 0

end Langlands.Archimedean
