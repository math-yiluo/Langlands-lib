import Langlands.Shimura.Unitary.UnitaryRestrictedSphericalMatchingReduction
import Langlands.Shimura.Unitary.UnitarySphericalParameterUniqueness

/-! # Spherical constituents of restricted similitude principal series -/

open NumberField

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

/-- A common spherical subquotient of a restricted similitude principal series and
a unitary principal series forces equality of the base-change eigenvalues. -/
theorem unitaryRestrictedSphericalMatching : UnitaryRestrictedSphericalMatchingStatement D :=
  unitaryRestrictedSphericalMatching_of_parameterUniqueness (D := D)
    (unitarySphericalParameterUniqueness D)

end Langlands.Shimura.CentralSimpleUnitaryData
