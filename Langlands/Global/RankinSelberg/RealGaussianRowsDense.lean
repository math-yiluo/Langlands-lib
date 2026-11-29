import Langlands.Analysis.PolynomialGaussianDensity
import Langlands.Global.RankinSelberg.RealEqualPolynomialGeneration

/-! # Density of real polynomial Gaussian rows -/

noncomputable section

open Set
open scoped SchwartzMap

set_option autoImplicit false

namespace Langlands.Global.RankinSelbergGlobal

open Langlands.Analysis.GaussianTaylorSchwartz (IsPolynomialGaussian polynomialGaussianDense)
open Langlands.Analysis.PolynomialGaussianFourier (gaussian)
open RealEqualPolynomialGeneration (IsGaussianPolynomialRow)

/-- Polynomial Gaussian rows at any fixed positive scale are dense in the Schwartz
space on real rows of positive dimension. -/
def RealPolynomialGaussianRowsDenseStatement : Prop :=
  ∀ (r : ℕ) (b : ℝ), 0 < b →
    Dense {Φ : 𝓢(Fin (r + 1) → ℝ, ℂ) | IsGaussianPolynomialRow b Φ}

theorem realPolynomialGaussianRowsDense : RealPolynomialGaussianRowsDenseStatement := by
  intro r b hb
  let Row := Fin (r + 1) → ℝ
  let E := EuclideanSpace ℝ (Fin (r + 1))
  let e : E ≃L[ℝ] Row := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (r + 1) => ℝ)
  let pullback : 𝓢(E, ℂ) →L[ℂ] 𝓢(Row, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm
  have hSurj : Function.Surjective pullback := by
    intro Φ
    refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e Φ, ?_⟩
    ext x
    change Φ (e (e.symm x)) = Φ x
    rw [e.apply_symm_apply]
  have hImage : Dense (pullback '' {Ψ : 𝓢(E, ℂ) | IsPolynomialGaussian b Ψ}) :=
    hSurj.denseRange.dense_image pullback.continuous
      (polynomialGaussianDense (r + 1) b hb)
  refine hImage.mono ?_
  rintro _ ⟨Ψ, ⟨p, hp⟩, rfl⟩
  refine ⟨p, fun x => ?_⟩
  change Ψ (e.symm x) = MvPolynomial.eval (fun i => (x i : ℂ)) p *
    (Real.exp (-b * ∑ i, x i ^ 2) : ℂ)
  have hx : (e.symm x).ofLp = x := e.apply_symm_apply x
  simpa only [gaussian, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, neg_mul, hx]
    using hp (e.symm x)

end Langlands.Global.RankinSelbergGlobal
