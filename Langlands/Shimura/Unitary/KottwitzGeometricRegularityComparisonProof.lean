import Langlands.Shimura.Unitary.KottwitzRegularChartFromCore
import Langlands.Shimura.Unitary.KottwitzSplitChartPoints

/-! # Geometric regularity in a Kottwitz chart -/
noncomputable section

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000

universe u v w uU

open NumberField
open Langlands.BaseChange.Unitary Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.KottwitzUnramified
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Shimura.KottwitzLocal

section Coordinates

variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {σ : SecondKindInvolution E K A} {n p l : ℕ} [Fact p.Prime]
  {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}

/-- Regularity can be tested before extending the individual matrix components. -/
theorem kottwitzGeometricRegularityComparison
    (X : UnramifiedExtensionDatum.{u, v, w, uU} c θ l)
    (γ : LocalPoints σ (rationalPrimePlace p)) : KottwitzGeometricRegularityComparison X γ := by
  constructor
  · exact fun h => separable_chart_of_isRegularSemisimple X.geometric h
  intro h i
  rw [pointMatrices_baseGeometricPoints, Matrix.charpoly_map, Polynomial.separable_map]
  exact h (harrisPlace p θ i)

end Coordinates
end Langlands.Shimura.KottwitzLocal
