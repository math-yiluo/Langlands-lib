import Langlands.BaseChange.CyclicInductionDiscreteSeriesGlobalComparisonStatement
import Langlands.BaseChange.CyclicInductionDiscreteSeriesTraceNonvanishingStatement
import Langlands.BaseChange.CyclicInductionRegularTransferStatement
import Langlands.TraceFormula.CyclicFieldGlobalizationProof

/-!
# `κ`-lifts of discrete series from the global trace comparison

This module proves that `CyclicInductionDiscreteSeriesLiftStatement` follows from three
statements: the global trace comparison `CyclicInductionDiscreteSeriesGlobalComparisonStatement`
(Henniart–Herb 1995, §§8.2–8.11 and Lemma 8.13), the local nonvanishing
`CyclicInductionDiscreteSeriesTraceNonvanishingStatement` (§8.12) and the regular transfer
`CyclicInductionRegularTransferStatement` (Theorem 3.8). The local extension is globalized by
`TraceFormula.cyclicFieldGlobalization`; the global comparison gives `π`, `A` and a constant `c`
with `tr τ(f) = c · tr(π(φ) ∘ A)`; the nonvanishing test function and its regular transfer show
`c ≠ 0`, and `π` is a `κ`-lift of `τ` with constant `c⁻¹`. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands

/-- The global trace comparison, the local nonvanishing of §8.12 and the regular transfer of
Theorem 3.8 imply Henniart–Herb, Theorem 8.1 (A)(i), at the universes `u` of the base field,
`v` of the extension field, `uV` of the space of the lift and `uW` of the space of the discrete
series. -/
def CyclicInductionDiscreteSeriesLiftFromGlobalComparisonStatement.{u, v, uV, uW} : Prop :=
  CyclicInductionDiscreteSeriesGlobalComparisonStatement.{u, v, uV, uW} →
    CyclicInductionDiscreteSeriesTraceNonvanishingStatement.{u, v, uW} →
    CyclicInductionRegularTransferStatement.{u, v} →
    CyclicInductionDiscreteSeriesLiftStatement.{u, v, uV, uW}

/-- Henniart–Herb, Theorem 8.1 (A)(i), from §§8.2–8.13 and Theorem 3.8: the constant of the
global trace comparison is nonzero, and its inverse is the constant of the `κ`-lift. -/
theorem cyclicInductionDiscreteSeriesLiftFromGlobalComparison.{u, v, uV, uW} :
    CyclicInductionDiscreteSeriesLiftFromGlobalComparisonStatement.{u, v, uV, uW} := by
  intro hcomp hnonvan htransfer F _ _ _ _ _ E _ _ _ _ _ _ _ σ₀ d m hσ hm κ hκc hκ b e₀ he₀
    hσe₀ W _ _ τ hτirr hτ
  obtain ⟨K, L, _, _, _, _, _, σK, hcyc, hinf, ⟨v₀, φ, ψ, hφ, hφ', hψa, hψσ, hψ⟩, -,
      hinert⟩ :=
    TraceFormula.cyclicFieldGlobalization F E σ₀ d hσ (Field.toIsField E)
  obtain ⟨V, _, _, π, hπ, A, c, hirr, hunit, hgen, hA, hid⟩ :=
    hcomp F E σ₀ d m hσ hm K L σK hcyc hinf v₀ φ ψ hφ hφ' hψa hψσ hψ hinert κ hκc hκ b e₀
      he₀ hσe₀ W τ hτirr hτ
  have := LocalFieldTopology.generalLinear_t2Space F (m * d)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
  have := LocalFieldTopology.generalLinear_t2Space E m
  have := LocalFieldTopology.generalLinear_locallyCompactSpace E m
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
  let : MeasurableSpace (GeneralLinear (m * d) F) := borel _
  have : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear m E) := borel _
  have : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
  have hc : c ≠ 0 := by
    intro hc0
    let μG : Measure (GeneralLinear (m * d) F) := Measure.haar
    have : μG.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
    let μH : Measure (GeneralLinear m E) := Measure.haar
    have : μH.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
    obtain ⟨f, hfreg, hfcomp, hfne⟩ :=
      hnonvan F E σ₀ d m hσ hm κ hκc hκ b e₀ he₀ hσe₀ W τ hτirr hτ μH
    obtain ⟨φ', hφreg, hmatch⟩ :=
      (htransfer F E σ₀ d m hσ κ hκ b e₀ he₀ hσe₀ μG μH).2 f hfreg hfcomp
    exact hfne (by rw [hid μG μH φ' f hφreg hfreg hmatch, hc0, zero_mul])
  refine ⟨V, _, _, π, hπ, A, c⁻¹, hirr, hunit, hgen, inv_ne_zero hc, hA, ?_⟩
  intro μG _ μH _ φ' f hφreg hfreg hmatch
  rw [hid μG μH φ' f hφreg hfreg hmatch, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

end Langlands.BaseChange
