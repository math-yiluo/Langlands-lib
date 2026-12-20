import Langlands.Analysis.Local.HomogeneousPolynomialNegativePower
import Mathlib.Algebra.Polynomial.Reverse

/-! # Uniform negative moments from a single polynomial value -/

noncomputable section
open MeasureTheory
open scoped ENNReal Polynomial

namespace Langlands.Endoscopy.Weighted

universe u

/-- Reciprocal parametrization gives the same leading coefficient in
all directions, including directions of smaller degree. -/
def ReciprocalLineStatement : Prop :=
  ∀ (F : Type u) [Field F] (ι : Type) [Fintype ι] (d : ℕ)
    (p : MvPolynomial ι F), p.totalDegree ≤ d →
    ∀ y, MvPolynomial.eval y p ≠ 0 → ∀ x : ι → F,
      ∃ q : F[X], q.natDegree = d ∧ q.leadingCoeff = MvPolynomial.eval y p ∧
        ∀ s : F, s ≠ 0 → q.eval s = s ^ d * MvPolynomial.eval (y + s⁻¹ • x) p

/-- A nonnegative function with uniformly bounded integrals along these
lines has a uniform integral bound on the compact set. -/
def RadialAverageStatement : Prop :=
  ∀ (F : Type u) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
    [MeasurableSpace F] [BorelSpace F] (ι : Type) [Fintype ι]
    [MeasurableSpace (ι → F)] [BorelSpace (ι → F)]
    (ν : Measure F) [ν.IsAddHaarMeasure] (μ : Measure (ι → F)) [μ.IsAddHaarMeasure]
    (K : Set (ι → F)), IsCompact K →
      ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ y ∈ K, ∀ (M : ℝ≥0∞) (f : (ι → F) → ℝ≥0∞), Measurable f →
        (∀ x, (∫⁻ s in {s : F | ‖s‖ = 1}, f (y + s⁻¹ • x) ∂ν) ≤ M) →
          (∫⁻ z in K, f z ∂μ) ≤ C * M

/-- Uniform in the coefficients of the polynomial. The exponent is chosen
before the number of variables, the compact set and the lower bound. -/
def UniformPolynomialMomentStatement : Prop :=
  ∀ (F : Type u) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
    [MeasurableSpace F] [BorelSpace F] (d : ℕ),
    ∃ δ : ℝ, 0 < δ ∧ ∀ (ι : Type) [Fintype ι]
      [MeasurableSpace (ι → F)] [BorelSpace (ι → F)]
      (μ : Measure (ι → F)) [μ.IsAddHaarMeasure] (K : Set (ι → F)), IsCompact K →
      ∀ c : ℝ, 0 < c → ∃ C : ℝ≥0∞, C < ∞ ∧
        ∀ p : MvPolynomial ι F, p.totalDegree ≤ d →
          (∃ y ∈ K, c ≤ ‖MvPolynomial.eval y p‖) →
          (∀ᵐ z ∂μ, MvPolynomial.eval z p ≠ 0) ∧
          (∫⁻ z in K, ENNReal.ofReal (‖MvPolynomial.eval z p‖ ^ (-δ)) ∂μ) ≤ C

def PolynomialMomentsStatement : Prop :=
  ReciprocalLineStatement.{u} ∧ RadialAverageStatement.{u} ∧ UniformPolynomialMomentStatement.{u}

end Langlands.Endoscopy.Weighted
