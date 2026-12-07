import Langlands.Shimura.Satake.ChartFiniteCosets
import Langlands.Shimura.Unitary.UnitaryChartValuation

/-! # Lifting degree-zero chart Cartan tests -/

open NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzUnramified KottwitzUnramified.Satake SatakeAlgebra LevelHecke

variable {E K : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  {p : Langlands.Global.FinitePlace ℚ} {n : ℕ}
  {A : Type} [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {D : CentralSimpleUnitaryData E K A n} (c : UnramifiedChart D.toSecondKindInvolution p n)
  (hp : IsUnramifiedAt p K)

/-- The Satake polynomial of a degree-zero chart double-coset indicator
comes from the unitary chart Satake transform. -/
def UnitaryCartanLiftStatement : Prop :=
  ∀ m : unitaryCocharacters E K p n,
    ∃ a : LevelHeckeAlgebra ℂ (unitaryLevel c),
      unitaryCocharacterAlgebraInclusion ((unitaryChartValuation c hp).satake ℂ a) =
        (chartValuation c hp (Nat.zero_lt_of_lt D.rank_gt_one)).satake ℂ
          (doubleCosetElement ℂ c.level (c.cocharPoint m.1).1 (finite_doubleCosets c hp m.1))

end Langlands.Shimura.CentralSimpleUnitaryData
