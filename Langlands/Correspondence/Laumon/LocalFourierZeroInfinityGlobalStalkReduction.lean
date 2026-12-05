import Langlands.Correspondence.Laumon.LocalFourierGlobalMonodromyInputs
import Langlands.Correspondence.Laumon.LocalFourierInfinityFactors
import Langlands.Correspondence.Laumon.LocalFourierStalkComparison

/-!
# The stalk at `(0, ∞')` from the chart comparison

Laumon 1987, Lemme (2.4.2.1)(i), printed p. 162, identifies degree `-1` of the stalk at the image
of the closed pair `(0, ∞')` of the vanishing cycles of the global Fourier kernel of `j_!F[1]`
with `F^(0,∞')(F|η₀)`, compatibly with the arithmetic actions. This module proves that
`LocalFourierChartComparisonStatement` implies `LocalFourierZeroInfinityGlobalStalkStatement`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Origin

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The restriction of `j_!F[1]` to the origin trait represents `V`, through an isomorphism
`F|η₀ ≅ V`: it is `j_!(F|η₀)[1]` by `zeroExtendedShift_originTraitIso`, followed by the image of
`F|η₀ ≅ V` under `j_!(-)[1]`. -/
def zeroExtendedShiftOriginRepresentative (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero))
    (a : F.upperStar ℓ (puncturedEndToGm k .zero) ≅ V) :
    LocalFourierRepresentative ℓ (zeroExtendedShift k ℓ F) V .zeroInfinity :=
  zeroExtendedShift_originTraitIso ℓ F ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).mapIso
      ((DerivedCategory.singleFunctor _ 0).mapIso
        ((adicSheafEquivCondensedMod ℓ (puncturedEnd k .zero)).functor.mapIso
          ((ObjectProperty.ι _).mapIso a))))

end Origin

/-- The chart comparison of Laumon (2.4.2.1) implies the equivariant identification of the stalk
at `(0, ∞')`. -/
def LocalFourierZeroInfinityGlobalStalkReductionStatement : Prop :=
  LocalFourierChartComparisonStatement.{u} → LocalFourierZeroInfinityGlobalStalkStatement.{u}

set_option maxHeartbeats 400000 in
/-- **The stalk at `(0, ∞')`** (Laumon 1987, Lemme (2.4.2.1)(i), printed p. 162). The
restriction of `j_!F[1]` to the origin trait is `j_!(F|η₀)[1]`, a representative of `V`
through `F|η₀ ≅ V`. The chart comparison for the phase `(0, ∞')` gives an invertible comparison
`Θ` from the pullback of the global vanishing cycles to the local vanishing cycles of the kernel
of `V` shifted by `2`, intertwining the action maps of a system `S` on the global chart with those
of a local system `T`; `localFourierStalkComparisonIso` and
`localFourierStalkComparisonIso_comm` turn it into the equivariant identification of stalks. -/
theorem localFourierZeroInfinityGlobalStalkReduction :
    LocalFourierZeroInfinityGlobalStalkReductionStatement.{u} := by
  intro hChart k _ _ ℓ _ _ ψ _ F V hFV
  obtain ⟨a⟩ := hFV
  obtain ⟨_, S, T, bc, hS, hExchange⟩ := hChart k ℓ ψ .zeroInfinity
  obtain ⟨t, _, hCompare⟩ := hExchange (zeroExtendedShift k ℓ F)
  obtain ⟨θ, _, hΘ, hEq⟩ := hCompare V (zeroExtendedShiftOriginRepresentative ℓ F V a)
  exact ⟨S, T, @localFourierStalkComparisonIso k _ _ ℓ _ _ ψ .zeroInfinity
      (zeroExtendedShift k ℓ F) _ _ hΘ, hS,
    fun σ => @localFourierStalkComparisonIso_comm k _ _ ℓ _ _ ψ .zeroInfinity S T
      (zeroExtendedShift k ℓ F) _ _ hΘ hEq σ⟩

end Langlands.Henniart.Laumon
