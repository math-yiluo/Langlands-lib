import Langlands.BaseChange.Unitary.SimilitudeChartNormFibre
import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription

/-! # The regular chart norm fibre comparison -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*}
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} [NeZero n] (D : SimilitudeChartDatum (F₀ := F₀) F n)
  (c : ChartMultiplierConstraint)

/-- The multiplier comparison and finite class indexing of the regular chart fibres. -/
theorem chartNormFibreComparison [Finite I] [Nonempty I] : ChartNormFibreComparison D c :=
  D.chartNormFibreComparison_of_classDescription c
    (fun i => unramifiedSimilitudeRegularClassDescription (D.relative i))

end Langlands.BaseChange.Unitary
