import Langlands.Correspondence.Laumon.LocalFourierGlobalMonodromyInputs
import Langlands.Correspondence.Laumon.LocalFourierInfinityFactors

/-!
# Vanishing of the stalk at `(∞, ∞')` from the chart comparison

Laumon 1987, Lemme (2.4.2.1), printed p. 162, identifies the stalk at the image of a closed pair
of the vanishing cycles of the global Fourier kernel with the corresponding local Fourier
transform. For the pair `(∞, ∞')` and the input `j_!F[1]`, whose restriction to the punctured
trait at `∞` is `F|η_∞[1]`, this stalk is `F^(∞,∞')(F|η_∞)` in degree `-1`. By (2.5.3),
pp. 165–167, it vanishes when `F` is tame at `∞`. This module proves that
`LocalFourierChartComparisonStatement` and `LocalFourierTameVanishingStatement` imply
`LocalFourierInfinityInfinityGlobalVanishingStatement`.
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

section Comparison

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "s̄" => Spec (CommRingCat.of (strictResidueRing k))
local notation "A" => Over.left (fourierLine k)

end Comparison

/-- The chart comparison and the vanishing of `F^(∞,∞')` on tame inputs imply the vanishing of
degree `-1` of the global stalk at `(∞, ∞')` for `j_!F[1]` with `F` tame at `∞`. -/
def LocalFourierInfinityInfinityGlobalVanishingReductionStatement : Prop :=
  LocalFourierChartComparisonStatement.{u} → LocalFourierTameVanishingStatement.{u} →
    LocalFourierInfinityInfinityGlobalVanishingStatement.{u}

/-- **Vanishing at `(∞, ∞')`** (Laumon 1987, Lemme (2.4.2.1)(iii), printed p. 162, and (2.5.3),
pp. 165–167). The restriction of `j_!F[1]` to the punctured trait at `∞` represents `F|η_∞`, so
the chart comparison identifies the degree `-1` stalk at `(∞, ∞')` with `F^(∞,∞')(F|η_∞)`, which
vanishes for `F` tame at `∞`. -/
theorem localFourierInfinityInfinityGlobalVanishingReduction :
    LocalFourierInfinityInfinityGlobalVanishingReductionStatement.{u} := by
  intro hChart hTame k _ _ ℓ _ _ ψ hψ F hF
  obtain ⟨⟨T⟩, hInfinity⟩ :=
    nonempty_localFourierGlobalStalkIso_of_chartComparison ℓ ψ .infinityInfinity hChart
  obtain ⟨e⟩ := hInfinity _ _ (zeroExtendedShift_puncturedInfinityIso ℓ F)
  exact ((hTame k ℓ ψ hψ T).2 _ hF).2.2.2.of_iso e

end Langlands.Henniart.Laumon
