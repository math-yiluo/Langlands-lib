import Langlands.Shimura.Satake.ChartUnipotentCayleyStatement

/-! # Triangular formulas in unipotent Cayley coordinates -/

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

variable (c : UnramifiedChart σ p n)

/-- Conjugate a chart matrix by the inverse of the torus point `t`. -/
def chartAdInv (t : c.torus) (X : MatrixProduct K p n) : MatrixProduct K p n :=
  (pointUnit c.charts (t⁻¹ : c.torus).1 : MatrixProduct K p n) * X *
    (pointUnit c.charts t.1 : MatrixProduct K p n)

/-- A difference of depth `d` is sent to its prescribed linear part up to a
matrix of depth `d+1`. -/
def HasChartLinearPart (f : ChartSkewUpper c → ChartSkewUpper c)
    (L : MatrixProduct K p n → MatrixProduct K p n) : Prop :=
  ∀ (d : ℕ) (X Y : ChartSkewUpper c),
    MatrixDepth (F := _) (n := n) d (X.1 - Y.1) →
    MatrixDepth (F := _) (n := n) (d + 1) ((f X).1 - (f Y).1 - L (X.1 - Y.1))

/-- The diagonal blocks of left translation in Cayley coordinates are the
identity. Those of the Lang map for `t` are `1 - Ad(t⁻¹)`. -/
def ChartUnipotentTriangularStatement : Prop :=
  ∀ (e : ChartSkewUpper c ≃ₜ chartUnipotent c), IsChartUnipotentCayley c e →
    (∀ a : chartUnipotent c, HasChartLinearPart c (fun X => e.symm (a * e X)) id) ∧
    ∀ t : c.torus, ∃ L : chartUnipotent c → chartUnipotent c, Continuous L ∧
      (∀ u, (L u).1 = (t⁻¹ : c.torus).1 * (u⁻¹ : chartUnipotent c).1 * t.1 * u.1) ∧
      HasChartLinearPart c (fun X => e.symm (L (e X))) (fun X => X - chartAdInv c t X)

end Langlands.Shimura.KottwitzUnramified.Satake
