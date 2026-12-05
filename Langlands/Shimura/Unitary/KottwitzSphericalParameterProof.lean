import Langlands.Shimura.Unitary.KottwitzSphericalParameterReduction
import Langlands.Shimura.Unitary.KottwitzChartLevelCompactOpenProof
import Langlands.Shimura.Unitary.KottwitzSatakeCharacterProof

/-! # Existence of principal-series parameters for spherical chart representations

See `KottwitzSphericalParameterProof.md`.
-/

open NumberField

set_option autoImplicit false

universe u v w uL uV uΩ

namespace Langlands.Shimura.KottwitzUnramified

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable (σ : SecondKindInvolution E K A) (n : ℕ)

/-- Every admissible spherical representation that is irreducible after scalar extension
has an unramified principal-series parameter. -/
theorem sphericalParameterExistence :
    SphericalParameterExistenceStatement.{u, v, w, uL, uV, uΩ} σ n :=
  sphericalParameterExistence_of σ n (chartLevelCompactOpen σ n)
    (sphericalHeckeCharacterRealization σ n)

end Langlands.Shimura.KottwitzUnramified
