import Langlands.Stabilization.Local.SL2Shell
import Mathlib.Analysis.Complex.MeanValue

/-! # The split spherical correction over ℚ₃ -/

noncomputable section
open Real
namespace Langlands.Stabilization.Local.SL2Check

/-- Contribution from the integral ball and the shells of radii `3^(n+1)`
in the unnormalized opposite intertwiner. -/
def shellSum (z : ℂ) : ℂ := 1 + ∑' n : ℕ, (2 / 3 : ℂ) * z ^ (n + 1)

/-- Rational continuation of the spherical scalar, with `z = χ(3)`. -/
def scalar (z : ℂ) : ℂ := (3 - z) / (3 * (1 - z))

/-- Opposite member of the family, `r` the half-shift on the uniformizer. -/
def oppositeFamily (z r : ℂ) : ℂ :=
  (scalar z * scalar z⁻¹) / (scalar (z * r) * scalar (z * r)⁻¹) *
    (scalar (z * r ^ 2) / scalar z)

/-- The regularized spherical weighted trace. -/
def traceValue (z : ℂ) : ℂ := 4 * z / ((z - 3) * (3 * z - 1))

/-- Compact inverse transform at height zero. The two radii are reciprocal. -/
def compactCoefficient (J : ℂ → ℂ) (a : ℂ) (R : ℝ) : ℂ :=
  a * circleAverage J 0 R + (1 - a) * circleAverage J 0 R⁻¹

/-- Arthur's normalized intertwiner is the identity between spherical lines.
The contribution of the opposite member is the derivative of this constant. -/
def normalizedTrace (_ : ℂ) : ℂ := deriv (fun _ : ℂ => (1 : ℂ)) 1 / 2

def SphericalStatement : Prop :=
  (∀ z : ℂ, ‖z‖ < 1 → shellSum z = scalar z) ∧
  (∀ z : ℂ, z ≠ 0 → z ≠ 1 → z ≠ 3 → 3 * z ≠ 1 →
    oppositeFamily z 1 = 1 ∧ HasDerivAt (oppositeFamily z) (2 * traceValue z) 1) ∧
  (∀ z : ℂ, ‖z‖ = 1 → DifferentiableAt ℂ traceValue z) ∧
  circleAverage traceValue 0 1 = -(1 / 2 : ℂ) ∧
  ∀ (R : ℝ), 0 < R → R < 1 / 3 →
    circleAverage traceValue 0 R = 0 ∧ circleAverage traceValue 0 R⁻¹ = 0 ∧
    ∀ a : ℂ, compactCoefficient traceValue a R = 0 ∧
      compactCoefficient traceValue a R = compactCoefficient normalizedTrace a R

end Langlands.Stabilization.Local.SL2Check
