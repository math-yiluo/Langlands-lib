import Langlands.BaseChange.Unitary.SimilitudeRegularLeviProductMatching

/-! # The inputs for the regular spherical induction -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

/-- The fibre normalization, the two Levi reductions and the product Levi
identity suffice for regular spherical descent with field coefficients. -/
def SimilitudeRegularSphericalDescentOfInputs
    (F : Type) [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] : Prop :=
  (∀ (n : ℕ) [NeZero n] (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n),
    IsField E.base.M →
      SimilitudeRegularFibreNormalization E ∧
      SimilitudeRegularLeviFibreReduction E ∧
      SimilitudeRegularLeviSumDescent E ∧
      SimilitudeRegularLeviProductMatching E) →
  SimilitudeRegularSphericalDescent (F := F)

end Langlands.BaseChange.Unitary
