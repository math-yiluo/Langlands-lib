import Langlands.Stabilization.Local.SL2RealKernel
import Langlands.Stabilization.Local.Archimedean.ChamberTransform

/-! # Real split spherical line with even inducing character -/

noncomputable section
open Filter MeasureTheory
open scoped Topology FourierTransform SchwartzMap
namespace Langlands.Stabilization.Local.SL2Real
open Langlands.Stabilization.Local.Archimedean

/-- Ratio of the spherical unnormalized eigenvalue to the divisor. -/
def ratio (r : ℂ → ℂ) (z : ℂ) : ℂ := gammaZero z / r z

/-- The continued normalized eigenvalue on the even spherical line. -/
def normalized (_ : ℂ) : ℂ := 1

/-- The upper member is the identity. The lower member has the indicated
half-shift scalar and the quotient of the eigenvalues at full shift. -/
def oppositeMember (r : ℂ → ℂ) (z s : ℂ) : ℂ :=
  r (-z) * (r (z + s / 2))⁻¹ * (r (-z - s / 2))⁻¹ * r (z + s)

def chamberQuotient (r : ℂ → ℂ) (z s : ℂ) : ℂ := (1 - oppositeMember r z s) / s

/-- Rank-one rational weighted trace on a displaced contour. -/
def rationalTrace (J : ℝ → ℝ → ℂ) (ν t : ℝ) : ℂ :=
  -deriv (oppositeMember normalized (ν + axis t)) 0 * J ν t

/-- The sum of the two height integrals with the first cutoff and its complement. -/
def compactCoefficient (J : ℝ → ℝ → ℂ) (w ν μ H : ℝ) : ℂ :=
  (w : ℂ) * shiftedHeight (rationalTrace J) ν H +
    (1 - (w : ℂ)) * shiftedHeight (rationalTrace J) μ H

def SphericalStatement : Prop :=
  GammaOneStatement →
  (∀ z : ℂ, (∀ n : ℕ, z ≠ -n) →
    ratio (realRootRho 0) z = normalized z ∧ ratio (realRootFactor 0) z = normalized z) ∧
  (∀ (t : ℝ), t ≠ 0 → ∀ h : 𝓢(ℝ, ℂ),
    Tendsto (fun s => chamberQuotient gammaZero (axis t) s * (𝓕⁻ h) t)
      (𝓝[≠] 0) (𝓝 (weightedTrace h t))) ∧
  (∀ z, Tendsto (chamberQuotient normalized z) (𝓝[≠] 0) (𝓝 0)) ∧
  ∀ J, (∀ ν t, rationalTrace J ν t = 0) ∧
    ∀ w ν μ H, compactCoefficient J w ν μ H = 0

end Langlands.Stabilization.Local.SL2Real
