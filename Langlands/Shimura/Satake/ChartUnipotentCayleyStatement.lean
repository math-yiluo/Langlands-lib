import Langlands.Shimura.Satake.ChartUnipotentStatement
import Langlands.Shimura.Satake.UpperMatrixCayleyStatement

/-! # Cayley coordinates on the chart's unipotent subgroup -/

noncomputable section

open NumberField IsDedekindDomain

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzUnramified.Satake

variable {E K A : Type*}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

/-- Strictly upper triangular chart matrices negated by the involution. -/
abbrev ChartSkewUpper (c : UnramifiedChart σ p n) :=
  {X : MatrixProduct K p n // MatrixDepth 1 X ∧ transportedInvolution σ c.charts X = -X}

/-- Both directions of the Cayley homeomorphism have polynomial formulas in
the matrix coordinates. -/
def IsChartUnipotentCayley (c : UnramifiedChart σ p n)
    (e : ChartSkewUpper c ≃ₜ chartUnipotent c) : Prop :=
  (∀ X, (pointUnit c.charts (e X).1 : MatrixProduct K p n) =
    1 + upperCayleySeries (1 / 2) X.1) ∧
  ∀ u, (e.symm u).1 =
    upperCayleySeries (-(1 / 2)) ((pointUnit c.charts u.1 : MatrixProduct K p n) - 1)

/-- The chart's unipotent subgroup admits a Cayley homeomorphism with the
strictly upper triangular skew matrices. -/
def ChartUnipotentCayleyStatement (c : UnramifiedChart σ p n) : Prop :=
  ∃ e : ChartSkewUpper c ≃ₜ chartUnipotent c, IsChartUnipotentCayley c e

end Langlands.Shimura.KottwitzUnramified.Satake
