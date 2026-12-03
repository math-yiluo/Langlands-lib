import Langlands.BaseChange.GeneralLinearSchwartzDiscriminantIntegrabilityLogReduction
import Langlands.BaseChange.GeneralLinearSchwartzOrbitalLogBoundProof
import Langlands.BaseChange.SquareIntegrableCoefficientDiscriminantIntegrabilityReduction

/-! # Integrability of discriminant-weighted square-integrable coefficients of `GL_n` -/

namespace Langlands.BaseChange

universe u uW

/-- The discriminant-normalized orbital bound with a logarithmic loss gives integrability
of discriminant-weighted square-integrable coefficients on the determinant window. -/
theorem squareIntegrableCoefficientDiscriminantIntegrability_of_orbitalLogBound
    (h : GeneralLinearSchwartzOrbitalLogBoundStatement.{u}) :
    SquareIntegrableCoefficientDiscriminantIntegrabilityStatement.{u, uW} :=
  squareIntegrableCoefficientDiscriminantIntegrabilityReduction
    (generalLinearSchwartzDiscriminantIntegrability_of_orbitalLogBound h)

/-- Every square-integrable coefficient of `GL_n(F)` is integrable against `|D|⁻¹ᐟ²`
on the window `0 ≤ ord_F(det g) < n`. -/
theorem squareIntegrableCoefficientDiscriminantIntegrability :
    SquareIntegrableCoefficientDiscriminantIntegrabilityStatement.{u, uW} :=
  squareIntegrableCoefficientDiscriminantIntegrability_of_orbitalLogBound
    generalLinearSchwartzOrbitalLogBound

end Langlands.BaseChange
