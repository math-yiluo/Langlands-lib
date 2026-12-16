import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Powerset

/-! # Specialization of a finite family of power series over a valuation ring -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RootValuation

variable {K I : Type*} [Field K]

/-- Adjoin divisions by powers of the common parameter that stay power series. -/
def parameterSaturation (A : Subring (I → PowerSeries K)) : Set (I → PowerSeries K) :=
  {b | ∃ n : ℕ, (fun i => PowerSeries.X ^ n * b i) ∈ A}

/-- The order is `d` and the leading coefficient is a unit of `R`. -/
def UnitLeadingTerm (R : ValuationSubring K) (d : ℕ) (s : PowerSeries K) : Prop :=
  (∀ n < d, PowerSeries.coeff n s = 0) ∧
  PowerSeries.coeff d s ≠ 0 ∧ PowerSeries.coeff d s ∈ R ∧ (PowerSeries.coeff d s)⁻¹ ∈ R

/-- The elementary symmetric functions of every row tuple have integral coefficients. -/
def IntegralSymmetricValues [Fintype I] (R : ValuationSubring K)
    (A : Subring (I → PowerSeries K)) : Prop :=
  ∀ b ∈ A, ∀ r n : ℕ, PowerSeries.coeff n
    (∑ S ∈ Finset.univ.powersetCard r, ∏ i ∈ S, b i) ∈ R

/-- Lower the determinant order one step at a time by operations over `R`
and division by the parameter. -/
def RowReductionStatement : Prop :=
  ∀ (K I : Type*) [Field K] [Fintype I] [DecidableEq I]
    (R : ValuationSubring K) (A : Subring (I → PowerSeries K)),
    (∀ a ∈ R, (fun _ : I => PowerSeries.C a) ∈ A) → (fun _ : I => PowerSeries.X) ∈ A →
    ∀ (B : Matrix I I (PowerSeries K)) (d : ℕ), (∀ i, B i ∈ A) → UnitLeadingTerm R d B.det →
      ∃ M : Matrix I I (PowerSeries K), (∀ i, M i ∈ parameterSaturation A) ∧
        UnitLeadingTerm R 0 M.det

/-- Integrality of symmetric functions and a determinant of constant order
under specialization force coefficientwise integrality of every component. -/
def OrbitIntegralityStatement : Prop :=
  ∀ (K I : Type*) [Field K] [Fintype I] [DecidableEq I]
    (R : ValuationSubring K) (A : Subring (I → PowerSeries K)),
    (∀ a ∈ R, (fun _ : I => PowerSeries.C a) ∈ A) → (fun _ : I => PowerSeries.X) ∈ A →
    IntegralSymmetricValues R A →
    ∀ (B : Matrix I I (PowerSeries K)) (d : ℕ), (∀ i, B i ∈ A) → UnitLeadingTerm R d B.det →
      ∀ b ∈ A, ∀ i n, PowerSeries.coeff n (b i) ∈ R

end Langlands.RootValuation
