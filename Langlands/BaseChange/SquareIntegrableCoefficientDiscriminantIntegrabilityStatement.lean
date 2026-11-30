import Langlands.BaseChange.CentralQuotientWindowMeasure
import Langlands.BaseChange.WeylIntegrationData

/-! # Discriminant-weighted integrability of a square-integrable coefficient -/

namespace Langlands.BaseChange

open MeasureTheory Langlands.JacquetLanglands

/-- For a representation `π` of `GL_n(F)` that is square-integrable modulo the center, every
coefficient `g ↦ ℓ(π(g) v)` with `ℓ` smooth is integrable against `|D(g)|^{-1/2}` over the
window `0 ≤ ord(det g) < n`, for every Haar measure on `GL_n(F)`. Here `D` is the Weyl
discriminant and `|·|` the normalized absolute value of `F`. Where `D(g) = 0` the weight is
the value `0⁻¹ = 0` of the field inverse. -/
def SquareIntegrableCoefficientDiscriminantIntegrabilityStatement.{u, uW} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    (μG : Measure (GeneralLinear n F)) [μG.IsHaarMeasure]
    {W : Type uW} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear n F) W),
    IsSquareIntegrable π → ∀ (v : W) (ℓ : SmoothDual π),
      IntegrableOn
        (fun g => (Real.sqrt
            (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)))⁻¹ *
          ‖ℓ.val (π g v)‖)
        (degreeWindow (determinantOrder F n) n 0) μG

end Langlands.BaseChange
