import Langlands.Stabilization.Local.Archimedean.AffineSpectrum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Uniqueness of symmetric affine coefficients, IX.8.4 -/

noncomputable section
open MeasureTheory Filter Topology Classical
namespace Langlands.Stabilization.Local.Archimedean

universe f h w x
namespace AffineSpectrum
variable {F : Type f} (S : AffineSpectrum.{f,h,w,x} F)

/-- Extension of a single test to the disjoint family of measured spaces. -/
def single (i : S.H) (v : S.X i → ℂ) : S.Coeff := Function.update 0 i v

/-- The Weyl orbit sum with the reciprocal of the character multiplier,
dual to `Symmetric`. For linear traces this reciprocal is the representative scalar. -/
def orbit (v : S.Coeff) : S.Coeff := fun i ξ =>
  ∑ g : S.W, (S.z g i : ℂ)⁻¹ * v (g • i) (S.move g i ξ)

variable [∀ i, TopologicalSpace (S.X i)]

/-- A bounded approximation hypothesis on the Paley–Wiener image.
The approximating sequence may use several intersecting affine subspaces. -/
def Approximation : Prop := ∀ (i : S.H) (v : S.X i → ℂ), Continuous v →
    (∃ M : ℝ, ∀ x, ‖v x‖ ≤ M) →
    ∃ (s : Finset S.H) (f : ℕ → F) (K : ℝ),
      (∀ n j, j ∉ s → S.χ (f n) j = 0) ∧
      (∀ n j x, ‖S.χ (f n) j x‖ ≤ K) ∧
      (∀ j, ∀ᵐ x ∂S.μ j, Tendsto (fun n => S.χ (f n) j x) atTop
        (𝓝 (S.orbit (S.single i v) j x)))

def Regular (u : S.Coeff) : Prop := ∀ i,
  Continuous (u i) ∧ Integrable (u i) (S.μ i) ∧ ∃ M : ℝ, ∀ x, ‖u i x‖ ≤ M

def Represents (u : S.Coeff) (J : F → ℂ) : Prop := ∀ f,
  (∀ i, Integrable (fun x => u i x * S.χ f i x) (S.μ i)) ∧
  HasSum (fun i => ∫ x, u i x * S.χ f i x ∂S.μ i) (J f)

end AffineSpectrum

/-- Separation with the linear trace normalization in the bounded integrable
case of IX.8.4, including the
rapidly decreasing coefficients of the proposition. -/
def AffineSeparationStatement : Prop :=
  ∀ {F : Type f} (S : AffineSpectrum.{f,h,w,x} F) [∀ i, TopologicalSpace (S.X i)]
    [∀ i, (S.μ i).IsOpenPosMeasure], S.Approximation →
    ∀ (u v : S.Coeff) (J : F → ℂ), S.Regular u → S.Regular v →
    S.Symmetric u → S.Symmetric v → S.Represents u J → S.Represents v J → u = v

end Langlands.Stabilization.Local.Archimedean
