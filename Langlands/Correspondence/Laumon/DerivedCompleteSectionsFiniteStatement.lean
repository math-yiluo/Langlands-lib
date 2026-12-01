import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.CondensedOrdinaryCompactCohomology
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.DerivedComplete.Separated
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralReduction

/-!
# Finite generation of the cohomology of derived complete complexes

Let `E ⊆ ℚ̄_ℓ` be a finite extension of `ℚ_ℓ` with ring of integers `𝒪_E`, and let `Y` be a
complex of `𝒪_E`-module objects on the pro-étale site of a scheme. This module states that if `Y`
is derived complete and the cohomology groups of the sections of its reductions modulo the powers
of `ℓ` are finite, then the cohomology groups of the sections of `Y` are finitely generated over
`𝒪_E`, as `DerivedCompleteSectionsFiniteStatement`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

/-- **Finite generation of the cohomology of a derived complete complex.** For a prime `ℓ`, a
finite extension `E ⊆ ℚ̄_ℓ` of `ℚ_ℓ`, a scheme `Z` and a complex `Y` of `𝒪_E`-module objects on
`Z_proét` that is derived complete (`derivedCompleteIntegers`): if every cohomology group
`Hᵏ RΓ(Z, Y ⊗ᴸ 𝒪_E/ℓ^(m+1))` of the terminal sections of the derived reduction of `Y` modulo
`ℓ^(m+1)` is finite, then every cohomology group `Hⁿ RΓ(Z, Y)` is a finitely generated module over
the global sections of `𝒪_E`. -/
def DerivedCompleteSectionsFiniteStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ) (Z : Scheme.{u})
    (Y : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) Z))),
    derivedCompleteIntegers ℓ E.1 Z Y →
    (∀ (m : ℕ) (k : ℤ), Finite ((DerivedCategory.homologyFunctor
        (ModuleCat.{u + 1} (MonObj.Γ (Profinite.integersModPowRingObj ℓ E.1 (m + 1)))) k).obj
          ((condensedRingCoefficientSections (Profinite.integersModPowRingObj ℓ E.1 (m + 1))
            Z).rightDerivedFunctor.obj
            ((Mod.extendScalars (integersModPowReduction Z ℓ E.1 (m + 1))).leftDerivedFunctor.obj
              Y)))) →
    ∀ n : ℤ, Module.Finite (MonObj.Γ (Profinite.padicIntegersRingObj ℓ E.1))
      ((DerivedCategory.homologyFunctor
        (ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicIntegersRingObj ℓ E.1))) n).obj
          ((condensedRingCoefficientSections (Profinite.padicIntegersRingObj ℓ E.1)
            Z).rightDerivedFunctor.obj Y))

end Langlands.Henniart.Laumon
