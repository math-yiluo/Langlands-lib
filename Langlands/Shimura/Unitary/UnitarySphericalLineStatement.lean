import Langlands.Shimura.Unitary.UnitaryChartValuation

/-! # The spherical line of the unitary principal series

The unitary level fixes a one-dimensional space in an unramified principal series.
The spherical Hecke action on this space is the evaluation of the unitary chart Satake
transform at the inducing character. See `UnitarySphericalLineStatement.md`.
-/

open NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.LevelHecke

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n} {p : Langlands.Global.FinitePlace ℚ}

/-- In the unramified unitary principal series the fixed space is a line with the
Satake character as its Hecke action. -/
def UnitarySphericalLineStatement (c : UnramifiedChart D.toSecondKindInvolution p n)
    (hp : IsUnramifiedAt p K) (ξ : unitaryTorus c →* ℂˣ) : Prop :=
  IsUnitaryUnramifiedCharacter c ξ →
    Nonempty (Langlands.fixedVectors (unitaryPrincipalSeries c ξ).representation
      (unitaryLevel c) ≃ₗ[ℂ] ℂ) ∧
    ∀ (a : LevelHeckeAlgebra ℂ (unitaryLevel c))
      (v : Langlands.fixedVectors (unitaryPrincipalSeries c ξ).representation (unitaryLevel c)),
      a • v = unitarySatakeCharacter c hp ξ a • v

end Langlands.Shimura.CentralSimpleUnitaryData
