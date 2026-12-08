import Langlands.Representation.RealReductive.UnitaryExponentialOrbitalGerm
import Langlands.Representation.RealReductive.UnitaryExponentialVandermonde
import Langlands.Representation.RealReductive.UnitaryNormalizedOrbital

/-!
# The normalized orbital germ in exponential coordinates

Exponential transport preserves the regular torus mass. The smooth multiplier
of the linear Vandermonde also preserves the collision derivative of the
Vandermonde at the origin.
-/

open Filter MeasureTheory
open scoped ContDiff Matrix.Norms.Operator Topology

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "G" => productUnitaryGroup ι n p
local notation "A" => ProductMatrices ι n
local notation "Angles" => TorusAngles ι n

/-- The linear Vandermonde times the group integral of a Lie-algebra test,
divided by the regular torus mass. -/
def unitaryNormalizedLieOrbital (μ : Measure G) (c : ℝ) (F : A → ℂ) (θ : Angles) : ℂ :=
  unitaryLieVandermonde θ * (unitaryLieTorusOrbitGroupIntegral μ F θ /
    (↑(c * (2 * Real.pi) ^ (Fintype.card ι * n)) : ℂ))

/-- A normalized group orbital germ is the normalized orbital germ of a
single Lie-algebra test multiplied by the exponential Vandermonde factor. -/
theorem exists_unitaryNormalizedExponentialGerm {f : G → ℂ} (hf : IsTestFunction ι n p f) :
    ∃ F : A → ℂ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ F 0 = f 1 ∧
      ∀ᶠ θ in 𝓝 (0 : Angles), ∀ (μ : Measure G) (c : ℝ),
        unitaryNormalizedOrbital μ c f θ =
          unitaryExponentialVandermondeFactor θ * unitaryNormalizedLieOrbital μ c F θ := by
  obtain ⟨F, hF, hK, hF₀, hnear⟩ := exists_unitaryExponentialOrbitalIntegralTest hf
  refine ⟨F, hF, hK, hF₀, ?_⟩
  filter_upwards [hnear] with θ hθ μ c
  rw [unitaryNormalizedOrbital, unitaryNormalizedLieOrbital, hθ μ,
    vandermonde_eq_unitaryExponentialVandermonde, mul_assoc]

private theorem eventually_unitaryExponentialVandermondeFactor_ne_zero :
    ∀ᶠ θ in 𝓝 (0 : Angles), unitaryExponentialVandermondeFactor θ ≠ 0 :=
  contDiff_unitaryExponentialVandermondeFactor.continuous.continuousAt.eventually_ne
    (by simp)

/-- The group and Lie-algebra regular sets agree in a neighborhood of the
origin in the common angle coordinates. -/
theorem eventually_unitaryVandermonde_ne_zero_iff_unitaryLieVandermonde_ne_zero :
    ∀ᶠ θ in 𝓝 (0 : Angles), vandermonde ι n θ ≠ 0 ↔ unitaryLieVandermonde θ ≠ 0 := by
  filter_upwards [eventually_unitaryExponentialVandermondeFactor_ne_zero
    (ι := ι) (n := n)] with θ hθ
  rw [vandermonde_eq_unitaryExponentialVandermonde, mul_ne_zero_iff]
  exact and_iff_right hθ

variable [DecidableEq ι]

/-- The two Vandermondes have the same reference derivative at zero. -/
theorem collisionDerivative_unitaryLieVandermonde_zero :
    collisionDerivative ι n 0 unitaryLieVandermonde 0 =
      collisionDerivative ι n 0 (vandermonde ι n) 0 := by
  let a := unitaryExponentialVandermondeFactor (ι := ι) (n := n)
  have ha₀ : a 0 = 1 := unitaryExponentialVandermondeFactor_zero
  have ha : ContDiffAt ℝ ∞ (fun θ => (a θ)⁻¹) 0 :=
    contDiff_unitaryExponentialVandermondeFactor.contDiffAt.inv (by simp)
  have h : unitaryLieVandermonde =ᶠ[𝓝 (0 : Angles)]
      (fun θ => vandermonde ι n θ * (a θ)⁻¹) := by
    filter_upwards [eventually_unitaryExponentialVandermondeFactor_ne_zero
      (ι := ι) (n := n)] with θ hθ
    rw [vandermonde_eq_unitaryExponentialVandermonde]
    change unitaryLieVandermonde θ = a θ * unitaryLieVandermonde θ * (a θ)⁻¹
    rw [mul_comm (a θ), mul_assoc, mul_inv_cancel₀ hθ, mul_one]
  calc
    collisionDerivative ι n 0 unitaryLieVandermonde 0 =
        collisionDerivative ι n 0 (fun θ => vandermonde ι n θ * (a θ)⁻¹) 0 := by
      unfold collisionDerivative
      rw [(h.iteratedFDeriv ℝ _).eq_of_nhds]
    _ = _ := by rw [collisionDerivative_vandermonde_mul _ ha, ha₀, inv_one, mul_one]

end

end Langlands.RealReductive
