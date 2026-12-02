import Langlands.Shimura.Unitary.HarrisDistinguishedLieFactor

/-! # The distinguished Casimir in Harris relative cohomology -/

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

/-- If the finite-dimensional twist has distinguished Casimir eigenvalue `c`, then
nonzero Harris cohomology forces the same eigenvalue on the irreducible module.
The twisting representations must be covariant under `K_∞`. -/
def HarrisDistinguishedCasimirStatement : Prop :=
  ∀ (n : ℕ) {I : Type*} [DecidableEq I] (d : I)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (harrisKInfinity n I d) V)
    (π : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)
    (τ : Representation ℂ (HarrisRealGroup n I d) W)
    (σ : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W),
    (harrisPair n I d).IsGKModule ρ π → IsIrreducibleGKModule ρ π →
    (∀ (k : harrisKInfinity n I d) X w, τ k (σ X w) = σ (harrisAd n I d k X) (τ k w)) →
    ∀ (c : ℂ), slCasimir (σ.comp (harrisDistinguishedLie d)) = c • (1 : Module.End ℂ W) →
    ∀ i : ℕ, Nontrivial (harrisTensorCohomology ρ π τ σ i) →
      slCasimir (π.comp (harrisDistinguishedLie d)) = c • (1 : Module.End ℂ V)

end Langlands.Shimura
