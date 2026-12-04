import Langlands.Correspondence.Laumon.LocalFourierZeroInfinityGlobalReduction
import Langlands.Correspondence.Laumon.LocalFourierInfinityZeroGlobalReduction
import Langlands.Correspondence.Laumon.InversionTargetEndRestriction

/-!
# Reduction of the left composition isomorphism to the chart comparisons

Laumon (1987), (2.5.6), printed p. 169, proves `a^* F^(∞',0)(F^(0,∞')(V))(1) ≅ V` by a global
calculation on the line. `LocalFourierLeftCompositionReductionStatement` (module
`LocalFourierLeftCompositionReduction`) reduces `LocalFourierLeftCompositionStatement` to the
concentration of the local Fourier transforms and three global inputs. This module replaces the
three global inputs by the two chart comparisons and the inversion formula:

- `LocalFourierZeroInfinityGlobalStatement` follows from `LocalFourierOriginPhaseLiftStatement`
  (`localFourierZeroInfinityGlobalReduction`);
- `LocalFourierInfinityZeroGlobalStatement` follows from
  `LocalFourierFiniteTargetPhaseLiftStatement` and `ArithmeticFourierInversionStatement`
  (`localFourierInfinityZeroGlobalReduction`);
- `FourierInvolutivityZeroEndStatement` follows from `ArithmeticFourierInversionStatement`
  (`fourierInvolutivityZeroEnd_of_inversion`, proved here from the restriction of the inversion
  target to the end at the origin, `inversionTargetEndRestrictionIso`).

The result is `LocalFourierLeftCompositionChartReductionStatement`, proved by
`localFourierLeftCompositionChartReduction`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- **Involutivity at `0` from the inversion formula** (Laumon (1987), Théorème (1.2.2.1),
printed p. 141, and Corollaire (1.2.2.3), printed p. 143). An inversion isomorphism
`𝓕ψ ⋙ 𝓕ψ ≅ a^*(-) ⊗ Q̄ℓ(-1)` turns `𝓗⁰(𝓕ψ(𝓕ψ(j_!F)))|η₀` into the restriction of the inversion
target, and `inversionTargetEndRestrictionIso` at the end `.zero` with shift `0` identifies its
reflected Tate twist with `F|η₀`. -/
theorem fourierInvolutivityZeroEnd_of_inversion
    (hinv : ArithmeticFourierInversionStatement.{u}) : FourierInvolutivityZeroEndStatement.{u} := by
  intro k _ _ ℓ _ _ ψ hψ
  obtain ⟨⟨α⟩, -⟩ := hinv k ℓ ψ hψ
  let Z := zeroExtensionFunctor k ℓ (fourierLine k) (gmOpen k)
  let H := lineEndCohomologyFunctor k ℓ .zero 0 ⋙ localFourierReflectionTateFunctor ℓ .zero
  let ε : Z ⋙ shiftFunctor _ (0 : ℤ) ≅ Z :=
    Functor.isoWhiskerLeft Z (shiftFunctorZero _ ℤ) ≪≫ Functor.rightUnitor Z
  exact ⟨Functor.isoWhiskerLeft Z (Functor.isoWhiskerRight α H) ≪≫
    (Functor.isoWhiskerRight ε _).symm ≪≫ inversionTargetEndRestrictionIso k ℓ .zero 0⟩

/-- **Reduction of the left composition isomorphism to the chart comparisons** (Laumon (1987),
(2.5.6), printed p. 169). The concentration of the local Fourier transforms, the finite-origin
phase statement, the finite-target phase statement and the inversion formula imply
`LocalFourierLeftCompositionStatement`. The two phase statements are taken at the universes of
the category of lisse sheaves on `𝔾_m` tame at `∞`. -/
def LocalFourierLeftCompositionChartReductionStatement : Prop :=
  LocalFourierConcentrationStatement.{u} → LocalFourierOriginPhaseLiftStatement.{u, u + 2, u + 1} →
    LocalFourierFiniteTargetPhaseLiftStatement.{u, u + 2, u + 1} →
    ArithmeticFourierInversionStatement.{u} → LocalFourierLeftCompositionStatement.{u}

/-- Combine `localFourierLeftCompositionReduction` with the reductions of its three global
inputs. -/
theorem localFourierLeftCompositionChartReduction :
    LocalFourierLeftCompositionChartReductionStatement.{u} := fun hC hO hT hinv =>
  localFourierLeftCompositionReduction hC (localFourierZeroInfinityGlobalReduction hO)
    (localFourierInfinityZeroGlobalReduction hT hinv) (fourierInvolutivityZeroEnd_of_inversion hinv)

end Langlands.Henniart.Laumon
