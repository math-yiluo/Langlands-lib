import Langlands.BaseChange.Unitary.SimilitudeChartNormVanishing
import Langlands.BaseChange.Unitary.SimilitudeChartSpherical
import Langlands.BaseChange.Unitary.SimilitudeChartSatakeInjectivityProof

/-! # Satake comparison on the multiplier charts -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000

namespace Langlands.BaseChange.Unitary

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*}
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} [NeZero n] (D : SimilitudeChartDatum (F₀ := F₀) F n)

/-- The Satake comparison for a finite nonempty product of similitude groups. -/
theorem chartSatakeComparison [Fintype I] [Nonempty I] (c : ChartMultiplierConstraint)
    : ChartSatakeComparison D c := by
  refine ⟨D.ambientDoubleCosetRestricts₀ c, D.ambientDoubleCosetRestrictsₑ c,
    D.exists_chartTorus_doubleCoset₀ c, D.exists_chartTorus_doubleCosetₑ c,
    D.multiplierOrd₀_mem_iff c, D.multiplierOrdₑ_mem_iff c,
    D.ν₀_radicalι₀, D.νₑ_radicalιₑ, D.ν₀_torusNorm, D.torusι₀_torusNorm_mem_J₀ c,
    fun _ _ h => D.cartanOrd₀_torusNorm_eq h, D.ord_commonNorm,
    D.exists_sphericalExtension₀ c, D.exists_sphericalExtensionₑ c,
    D.isProductNormPair_piTensor, D.chartTorusHaar₀ c, D.chartTorusHaarₑ c,
    D.isHaarMeasure_chartTorusHaar₀ c, D.isHaarMeasure_chartTorusHaarₑ c,
    D.chartTorusHaar₀_level c, D.chartTorusHaarₑ_level c, ?_⟩
  intro f φ F Φ hF hΦ
  exact ⟨D.satakeCoefficient₀_eq_chart c hF, D.satakeCoefficientₑ_eq_chart c hΦ,
    D.satakeCoefficient₀_eq_zero c hF, D.satakeCoefficientₑ_eq_zero c hΦ,
    D.isChartNormPair_iff c hF hΦ,
    fun h γ _ => D.eq_zero_of_not_scalarNormCondition D.productSatakeInjectivity c hF hΦ h γ⟩

end Langlands.BaseChange.Unitary
