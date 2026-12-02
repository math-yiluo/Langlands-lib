import Langlands.Cohomology.EtaleFiniteness.ProperReduction
import Langlands.Cohomology.EtaleFiniteness.ModuleAbelianProof
import Langlands.Cohomology.EtaleFiniteness.ConstantPrimeProof
import Langlands.Cohomology.EtaleFiniteness.ConstantCharProof

/-!
# Finiteness of étale cohomology of proper schemes with finite locally constant coefficients

This file proves `Langlands.Cohomology.ProperEtaleFinitenessStatement`, the finite locally
constant case of SGA 4, Exposé XIV, Corollaire 1.2: for a proper morphism `f : X ⟶ Spec K` with
`K` separably closed and a commutative ring `R`, every finite locally constant étale sheaf of
`R`-modules on `X` has finite cohomology groups `(EtaleDerivedSections.cohomology X R q).obj T`.

The theorem applies the reduction `properEtaleFiniteness_of_statements` (module
`Langlands.Cohomology.EtaleFiniteness.ProperReduction`) to its three inputs:

- `etaleModuleAbelianCohomology` (module `Langlands.Cohomology.EtaleFiniteness.ModuleAbelianProof`),
  the comparison of module and abelian étale cohomology on quasi-compact quasi-separated schemes;
- `properConstantPrimeEtaleFiniteness` (module
  `Langlands.Cohomology.EtaleFiniteness.ConstantPrimeProof`), finiteness of `Hᵠ(Y, ℤ/ℓ)` for `Y`
  proper over an algebraically closed field in which the prime `ℓ` is invertible;
- `properConstantCharEtaleFiniteness` (module
  `Langlands.Cohomology.EtaleFiniteness.ConstantCharProof`), finiteness of `Hᵠ(Y, ℤ/p)` for `Y`
  proper over an algebraically closed field of characteristic `p`.
-/

open CategoryTheory AlgebraicGeometry

universe u

set_option autoImplicit false

namespace Langlands.Cohomology

/-- **SGA 4, Exposé XIV, Corollaire 1.2, finite locally constant coefficients.** For a proper
morphism `f : X ⟶ Spec K` with `K` separably closed and a commutative ring `R`, every finite
locally constant étale sheaf of `R`-modules on `X` has finite étale cohomology groups in every
degree. -/
theorem properEtaleFiniteness {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) [IsProper f] (R : Type u) [CommRing R] :
    ProperEtaleFinitenessStatement f R :=
  properEtaleFiniteness_of_statements
    (fun Y _ _ S _ ↦ etaleModuleAbelianCohomology Y S)
    (fun _ _ _ _ g _ ℓ _ ↦ properConstantPrimeEtaleFiniteness g ℓ)
    (fun _ _ _ _ g _ p _ _ ↦ properConstantCharEtaleFiniteness g p) f R

end Langlands.Cohomology
