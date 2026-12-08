import Langlands.Representation.RealReductive.UnitaryRegularOrbitalIntegral
import Langlands.Representation.RealReductive.UnitaryTorusMass
import Langlands.Representation.RealReductive.UnitaryCartan.Vandermonde

/-!
# Vandermonde-normalized orbital integrals on the regular unitary torus

The group integral divided by the common regular centralizer mass gives a formula
independent of the choice of orbit measures. Multiplying by the Vandermonde yields
the smooth function on the regular angles used in the orbital derivative limit.
-/

open MeasureTheory MeasureTheory.Measure
open Langlands.TraceFormula
open scoped ContDiff

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {p : ι → ℕ}

local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n

/-- The Vandermonde times the group integral divided by the regular torus mass. -/
def unitaryNormalizedOrbital (μ : Measure G) (c : ℝ) (f : G → ℂ) (θ : Angles) : ℂ :=
  vandermonde ι n θ * (torusOrbitGroupIntegral μ f θ /
    (↑(c * (2 * Real.pi) ^ (Fintype.card ι * n)) : ℂ))

/-- On the regular angles the normalized function computes the specified quotient integral. -/
theorem unitaryNormalizedOrbital_eq {μ : Measure G} {c : ℝ} (hc : 0 < c) {f : G → ℂ}
    (hf : IsTestFunction ι n p f) {θ : Angles} (hθ : vandermonde ι n θ ≠ 0)
    (M : OrbitMeasures ι n p μ (torusPoint ι n p θ) c) :
    unitaryNormalizedOrbital μ c f θ =
      vandermonde ι n θ * orbitalIntegral (torusPoint ι n p θ) M.quotient f := by
  have hmass : (↑(c * (2 * Real.pi) ^ (Fintype.card ι * n)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos hc (pow_pos Real.two_pi_pos _)).ne'
  rw [unitaryNormalizedOrbital, ← centralizerMass_mul_unitary_orbitalIntegral hf
    ((unitaryVandermonde_ne_zero_iff θ).mp hθ) M,
    M.toReal_centralizer_univ_torusPoint ι n p hθ, mul_div_cancel_left₀ _ hmass]

/-- The normalized group integral is smooth on the regular angles. -/
theorem contDiffOn_unitaryNormalizedOrbital {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    {c : ℝ} {f : G → ℂ} (hf : IsTestFunction ι n p f) :
    ContDiffOn ℝ ∞ (unitaryNormalizedOrbital μ c f) {θ | vandermonde ι n θ ≠ 0} := by
  have hI := contDiffOn_torusOrbitGroupIntegral (μ := μ) hf isOpen_unitaryRegularAngles
    (fun θ hθ => (unitaryVandermonde_ne_zero_iff θ).mp hθ)
  exact contDiff_unitaryVandermonde.contDiffOn.mul (hI.div_const _)

end

end Langlands.RealReductive
