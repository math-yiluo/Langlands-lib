import Langlands.Correspondence.Laumon.KernelAcyclicity
import Langlands.Correspondence.Laumon.NearbyCycleCoefficients
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.Derived
import WeilConjectures.SixFunctors.ProEtale.Comparison.Defs

/-!
# An integral model of the Fourier kernel over `A × D'` with torsion reduction

Let `B̄ = B̄_ℚ̄ℓ` be the extended Fourier kernel of the constant coefficient on `D × D'`
(`extendedFourierKernel k ℓ ψ` applied to the unit), and `c : 𝔸¹_{D'} = A × D' ↪ D × D'` the
standard chart of the source projective line over `D'`. This file states that `c^* B̄` has an
integral model whose reduction modulo the maximal ideal is the torsion kernel
`infiniteFourierTorsionKernel` of a character with values in the residue field.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

/-- The standard chart `𝔸¹_{D'} ↪ ℙ¹_{D'} = D × D'` of the source projective line over the
dual projective line `D'`. -/
abbrev infiniteKernelSourceChart (k : Type u) [Field k] :
    𝔸(PUnit.{u + 1}; (fourierDualCompletion k).left) ⟶
      (Scheme.overProjectiveLine (fourierDualCompletion k)).left :=
  ProjectiveLine.affineChart (fourierDualCompletion k).left

/-- **An integral model of the kernel over `A × D'` with torsion reduction.** For a finite
field `k`, a prime `ℓ ≠ char k` and a nontrivial character `ψ : k → ℚ̄_ℓ`, there are a finite
extension `E` of `ℚ_ℓ` in `ℚ̄_ℓ`, a complex `B₀` of `𝒪_E`-module objects on `(A × D')_proét`, an
integer `d` and a character `ψ₀ : k → 𝔽_E` with some `ψ₀(c) - 1` a unit, such that:

- `B₀` is derived complete and lies in degrees `≥ d`;
- the rationalization `ℚ̄_ℓ ⊗_E (E ⊗_{𝒪_E} B₀)` is isomorphic to `c^* B̄_ℚ̄ℓ`;
- the reduction `𝔽_E ⊗ᴸ_{𝒪_E} B₀` corresponds, under the finite-coefficient equivalence, to the
  pro-étale sheaf `ν^*` of the torsion kernel `infiniteFourierTorsionKernel k 𝔽_E ψ₀` placed in
  degree `0`. -/
def InfiniteKernelIntegralModelStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    ∃ (E : PadicAlgCl.FiniteIntermediateField ℓ)
      (B₀ : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology 𝔸(PUnit.{u + 1}; (fourierDualCompletion k).left))
          Ab.{u + 1})
        (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1)
          𝔸(PUnit.{u + 1}; (fourierDualCompletion k).left))))
      (d : ℤ) (_ : Invertible (Fintype.card k :
        ULift.{u + 1} (PadicAlgCl.integersResidueField ℓ E.1)))
      (ψ₀ : AddChar k (ULift.{u + 1} (PadicAlgCl.integersResidueField ℓ E.1))),
      derivedCompleteIntegers ℓ E.1 _ B₀ ∧ B₀.IsGE d ∧ (∃ c : k, IsUnit (ψ₀ c - 1)) ∧
      Nonempty ((ladicRationalization ℓ E _).obj B₀ ≅
        L((infiniteKernelSourceChart k)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
          ((extendedFourierKernel k ℓ ψ).obj (𝟙_ _)).obj) ∧
      Nonempty ((finiteCoefficientDerivedEquivalence _
          (PadicAlgCl.integersResidueField ℓ E.1)).functor.obj
          ((L(Mod.extendScalars (coefficientMap
            (Profinite.padicIntegersRingObjToResidueField ℓ E.1) _))).obj B₀) ≅
        (comparisonUpperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (PadicAlgCl.integersResidueField ℓ E.1))) _).mapDerivedCategory.obj
          ((DerivedCategory.singleFunctor _ 0).obj
            (infiniteFourierTorsionKernel k
              (ULift.{u + 1} (PadicAlgCl.integersResidueField ℓ E.1)) ψ₀)))

end Langlands.Henniart.Laumon
