import Langlands.Shimura.Satake.CartanOrbitEliminationStatement
import Langlands.Shimura.Unitary.UnitaryChartValuation

/-! # The twisted Weyl subspace in the image of the unitary Satake transform -/

noncomputable section

open NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzUnramified SatakeAlgebra LevelHecke

variable {E K : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  {p : Langlands.Global.FinitePlace ℚ} {n : ℕ}

/-- The unit multiplying the coefficients at a Weyl translate. -/
def chartWeylFactor (s : localWeylGroup E K p n) (m : localCocharacters E K p n) : ℂˣ :=
  (complexSqrtPrime p).1 ^ weylExponent s m

variable {A : Type} [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {D : CentralSimpleUnitaryData E K A n} (c : UnramifiedChart D.toSecondKindInvolution p n)
  (hp : IsUnramifiedAt p K)

/-- A unitary cocharacter polynomial with twisted Weyl coefficients is a unitary
Satake transform. -/
def UnitarySatakeImageStatement : Prop :=
  ∀ P : AddMonoidAlgebra ℂ (unitaryCocharacters E K p n),
    HasTwistedCoefficients weylAct chartWeylFactor (unitaryCocharacterAlgebraInclusion P) →
    ∃ a : LevelHeckeAlgebra ℂ (unitaryLevel c), (unitaryChartValuation c hp).satake ℂ a = P

end Langlands.Shimura.CentralSimpleUnitaryData
