import Langlands.Shimura.Unitary.UnitaryUnramifiedBaseChange

/-! # The level and Iwasawa decomposition of the unitary chart

The unitary level of an unramified chart is compact and open. At an unramified prime,
the Borel subgroup and this level give an Iwasawa decomposition of the local unitary
group. See `UnitaryChartIwasawaStatement.md`.
-/

open NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.KottwitzUnramified

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n} {p : Langlands.Global.FinitePlace ℚ}

local notation "U" => PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (Sum.inr p)

/-- The unitary chart level is compact open, and gives Iwasawa decomposition at an
unramified prime. -/
def UnitaryChartIwasawaStatement (c : UnramifiedChart D.toSecondKindInvolution p n) : Prop :=
  IsOpen (unitaryLevel c : Set U) ∧ IsCompact (unitaryLevel c : Set U) ∧
    (IsUnramifiedAt p K → ∀ g : U, ∃ k ∈ unitaryLevel c, g * k ∈ unitaryBorel c)

end Langlands.Shimura.CentralSimpleUnitaryData
