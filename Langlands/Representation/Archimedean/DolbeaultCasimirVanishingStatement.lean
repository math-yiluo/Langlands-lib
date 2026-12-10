import Langlands.Representation.Archimedean.DolbeaultComplex
import Langlands.Representation.Archimedean.WignerLemma

/-!
# Vanishing of the Dolbeault cohomology off the Casimir scalar

For a pair `(𝔤, K)` with a Hermitian grading (`HermitianGrading`) and symmetric, `𝔤`-invariant and
`K`-invariant Casimir data, this file states `DolbeaultCasimirVanishingStatement`: if
`Ω_𝔨 − Z` acts on `E` by a scalar `c_E` and `Ω_V − c_E` is bijective, the Dolbeault cohomology
(`DolbeaultComplex`) vanishes, and so does the index when the cochain spaces are
finite-dimensional.

This file states the result and does not prove it. See `DolbeaultCasimirVanishingStatement.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uL uV uE uι

/-- **Vanishing off the Casimir scalar.** For `𝔤` finite-dimensional, symmetric,
`𝔤`-invariant and `K`-invariant Casimir data, a module `E` over `𝔨` with an action of `K` on which
`Ω_𝔨 − Z` acts by a scalar `c_E`, and a `𝔤`-module `V` with a compatible action of `K` on which
`Ω_V − c_E` is bijective: every cohomology group `H^q(C^•(V; E))` is zero, and the index
`I(V; E)` vanishes when every `C^q(V; E)` is finite-dimensional. No compatibility between the
actions of `𝔨` and `K` on `E` is assumed. -/
def DolbeaultCasimirVanishingStatement : Prop :=
  ∀ {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {P : HarishChandraPair K L} (G : HermitianGrading P) {ι : Type uι} [Fintype ι]
    {a b : ι → L},
    (∑ i, a i ⊗ₜ[ℂ] b i = ∑ i, b i ⊗ₜ[ℂ] a i) →
    (∀ x : L, ∑ i, (⁅x, a i⁆ ⊗ₜ[ℂ] b i + a i ⊗ₜ[ℂ] ⁅x, b i⁆) = 0) →
    (∀ k : K, ∑ i, P.ad k (a i) ⊗ₜ[ℂ] P.ad k (b i) = ∑ i, a i ⊗ₜ[ℂ] b i) →
    ∀ {E : Type uE} [AddCommGroup E] [Module ℂ E] (σK : Representation ℂ K E)
      (σ : P.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E) (cE : ℂ),
      UniversalEnvelopingAlgebra.lift ℂ σ (G.casimirKPart a b) = cE • 1 →
      ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V)
        (π : L →ₗ⁅ℂ⁆ Module.End ℂ V),
        (∀ (k : K) (X : L) (v : V), ρ k (π X v) = π (P.ad k X) (ρ k v)) →
        Function.Bijective ⇑(casimirOperator a b π - cE • (1 : Module.End ℂ V)) →
        (∀ q : ℕ, Subsingleton (G.dolbeaultCohomology ρ π σK σ q)) ∧
          ((∀ q : ℕ, FiniteDimensional ℂ (G.dolbeaultCochains ρ π σK σ q)) →
            G.dolbeaultIndex ρ π σK σ = 0)

end Langlands.Archimedean
