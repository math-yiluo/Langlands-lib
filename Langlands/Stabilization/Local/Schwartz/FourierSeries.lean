import Langlands.Stabilization.Local.ShiftedCoefficient
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Fourier series on the imaginary torus and on shifted contours -/

noncomputable section
open Classical MeasureTheory
open scoped ContDiff

namespace Langlands.Stabilization.Local.Schwartz

open Spectral

universe u

variable {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}

/-- Rapid decay on the lattice: `|l x| ^ N * ‖c x‖` is bounded for every real linear
form `l` and every exponent `N`. -/
def RapidlyDecreasing (c : Λ → ℂ) : Prop :=
  ∀ (l : V →ₗ[ℝ] ℝ) (N : ℕ), ∃ C : ℝ, ∀ x : Λ, |l x| ^ N * ‖c x‖ ≤ C

/-- Smoothness on the imaginary torus: the lift to the real dual is smooth along every
finite family of real linear forms. -/
def TorusSmooth (F : RealTorus Λ → ℂ) : Prop :=
  ∀ (n : ℕ) (e : Fin n → (V →ₗ[ℝ] ℝ)),
    ContDiff ℝ ∞ fun s : Fin n → ℝ => F (QuotientAddGroup.mk (∑ i, s i • e i))

/-- The Fourier coefficient `∫ F(μ) e^{-i⟨μ, x⟩} dμ` on the imaginary torus. -/
def torusCoefficient (σ : Measure (RealTorus Λ)) (F : RealTorus Λ → ℂ) (x : Λ) : ℂ :=
  ∫ t, F t * phase (-x) t ∂σ

/-- The Fourier series `μ ↦ ∑ₓ e^{i⟨μ, x⟩} c(x)` on the imaginary torus. -/
def series (c : Λ → ℂ) (t : RealTorus Λ) : ℂ :=
  ∑' x : Λ, phase x t * c x

/-- Fourier synthesis from rapidly decreasing coefficients, Fourier analysis of smooth
functions on the imaginary torus, and absolute convergence of the inversion formula on
a shifted contour that avoids the poles of a rational function in exponential
coordinates. -/
def FourierSeriesStatement : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (Λ : AddSubgroup V), FullLattice Λ →
    ∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ],
    (∀ c : Λ → ℂ, RapidlyDecreasing c →
      (∀ t, Summable fun x => phase x t * c x) ∧ TorusSmooth (series c) ∧
        torusCoefficient σ (series c) = c) ∧
    (∀ F : RealTorus Λ → ℂ, TorusSmooth F →
      RapidlyDecreasing (torusCoefficient σ F) ∧ series (torusCoefficient σ F) = F) ∧
    ∀ (F d g : Torus Λ → ℂ), d ∈ regular Λ → g ∈ regular Λ →
      (∀ z, d z ≠ 0 → F z * d z = g z) →
      ∀ ν : V →ₗ[ℝ] ℝ, (∀ t, d (contour ν t) ≠ 0) →
      ∀ t, Summable (fun x => monomial x (contour ν t) * shifted σ ν F x) ∧
        ∑' x, monomial x (contour ν t) * shifted σ ν F x = F (contour ν t)

end Langlands.Stabilization.Local.Schwartz
