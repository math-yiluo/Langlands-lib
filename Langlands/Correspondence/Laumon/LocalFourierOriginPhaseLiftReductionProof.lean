import Langlands.Correspondence.Laumon.LocalFourierOriginPhaseLiftAssembly
import Langlands.Correspondence.Laumon.LocalFourierChartComparisonNaturality

/-!
# Proof of the reduction of the finite-origin phase lift

`localFourierOriginPhaseLiftReduction` proves `LocalFourierOriginPhaseLiftReductionStatement`:
the finite-origin phase lift follows from its five inputs. It applies
`localFourierOriginPhaseLift_of_chartNaturality` and discharges that theorem's pointwise chart
square by `localFourierChartComparison_naturality` at the phase `.zeroInfinity`.
-/

noncomputable section

universe u v w

open CategoryTheory

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison.coefficientMonoid

namespace Langlands.Henniart.Laumon

set_option maxHeartbeats 400000 in
/-- **The finite-origin phase lift from its inputs.** The natural identification of the
generic monodromy at `∞'` with the nearby stalk, the singular points of `𝔾_m`, the functorial
chart comparison, the chart comparison on the three pointed charts and the tame vanishing imply
`LocalFourierOriginPhaseLiftStatement`. The chart-naturality hypothesis of
`localFourierOriginPhaseLift_of_chartNaturality` is `localFourierChartComparison_naturality` at
the phase `(0, ∞')`. -/
theorem localFourierOriginPhaseLiftReduction :
    LocalFourierOriginPhaseLiftReductionStatement.{u, v, w} := by
  intro hTM hB2 hD hCC hTV k _ _ ℓ _ _ ψ hψ S C _ K V q hperv hlisse htame htri
  exact localFourierOriginPhaseLift_of_chartNaturality hTM hB2 hD hCC hTV hψ
    (fun S₀ hS₀ T bc _ _ g _ _ y d₁ d₂ hd t₁ t₂ ht₁ ht₂ θ₁ θ₂ hθ₁ hθ₂ =>
      localFourierChartComparison_naturality ℓ ψ .zeroInfinity S₀ hS₀ T bc g y d₁ d₂ hd
        t₁ t₂ ht₁ ht₂ θ₁ θ₂ hθ₁ hθ₂)
    S K V q hperv hlisse htame htri

end Langlands.Henniart.Laumon
