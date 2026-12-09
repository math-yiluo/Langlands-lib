import Langlands.Shimura.Unitary.UnitarySphericalParameterUniquenessStatement
import Langlands.Shimura.Unitary.UnitarySphericalLine
import Langlands.Shimura.Unitary.UnitarySatakeImage
import Langlands.Shimura.Unitary.UnitaryPositionPolynomial

/-! # Uniqueness of the base-change parameters of a spherical subquotient -/

open NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzUnramified

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

omit [Module.Finite ℚ A] in
/-- Two unramified unitary principal series with a common spherical subquotient
have the same base-change eigenvalues at every place above the rational prime. -/
theorem unitarySphericalParameterUniqueness : UnitarySphericalParameterUniquenessStatement D := by
  intro p hp c ξ₁ ξ₂ Y _ _ τ hξ₁ hξ₂ hτ h₁ h₂ w
  have hχ := unitarySatakeCharacter_eq_of_subquotient c hp ξ₁ hξ₁ hξ₂ hτ h₁ h₂
  apply unitaryBaseChangeEigenvalues_eq_of_coeff_eq
  intro j
  obtain ⟨a, ha⟩ :=
    unitarySatakeImage c hp _ ((unitaryPositionPolynomial_properties c).1 w j)
  rw [← ha]
  exact DFunLike.congr_fun hχ a

end Langlands.Shimura.CentralSimpleUnitaryData
