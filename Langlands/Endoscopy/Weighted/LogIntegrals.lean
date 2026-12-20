import Langlands.Analysis.Local.HomogeneousPolynomialNegativePower
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # A power estimate for integrals of products of logarithms -/

noncomputable section
open MeasureTheory

namespace Langlands.Endoscopy.Weighted

universe u

/-- Each logarithm can occur signed or in absolute value. -/
def logWeight {Ω : Type} [Fintype Ω] (absolute : Ω → Bool) (x : Ω → ℝ) : ℝ :=
  ∏ ω, if absolute ω then |Real.log (x ω)| else Real.log (x ω)

/-- A bound paying for all logarithms with one arbitrarily small inverse power.
The second inequality retains a positive power of the cutoff. -/
def LogWeightStatement : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (B δ : ℝ), 0 < B → 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∀ (absolute : Ω → Bool) (x : Ω → ℝ),
      (∀ ω, 0 < x ω ∧ x ω ≤ B) →
      |logWeight absolute x| ≤ C * (1 + ∑ ω, x ω ^ (-δ)) ∧
      ∀ t : ℝ, (∃ ω, x ω ≤ t) →
        |logWeight absolute x| ≤ C * t ^ (δ / 2) * (1 + ∑ ω, x ω ^ (-δ))

/-- Each factor is bounded below on the integration set by the norm of a
scalar polynomial which attains a specified positive lower bound somewhere. -/
def PolynomialMinorants {F : Type u} [NontriviallyNormedField F]
    {ι Ω : Type} [MeasurableSpace (ι → F)] (K : Set (ι → F)) (D : ℕ) (c B : ℝ)
    (p : Ω → (ι → F) → ℝ) : Prop :=
  ∀ ω, Measurable (p ω) ∧ ∃ q : MvPolynomial ι F, q.totalDegree ≤ D ∧
    (∃ y ∈ K, c ≤ ‖MvPolynomial.eval y q‖) ∧
    ∀ x ∈ K, ‖MvPolynomial.eval x q‖ ≤ p ω x ∧ p ω x ≤ B

/-- The integrand of II.1.2 with the components specified by their norms. -/
def logIntegrand {X : Type u} {Ω : Type} [Fintype Ω] (absolute : Ω → Bool)
    (φ : X → ℂ) (p : Ω → X → ℝ) (x : X) : ℂ :=
  φ x * (logWeight absolute (fun ω => p ω x) : ℂ)

/-- The exponent is uniform even in the number of factors and the test.
Outside the small values of a factor its norm must be unchanged. -/
def LogIntegralEstimateStatement : Prop :=
  ∀ (F : Type u) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
    [MeasurableSpace F] [BorelSpace F] (D : ℕ),
    ∃ e : ℝ, 0 < e ∧ ∀ (ι Ω : Type) [Fintype ι] [Fintype Ω]
      [MeasurableSpace (ι → F)] [BorelSpace (ι → F)]
      (μ : Measure (ι → F)) [μ.IsAddHaarMeasure] (K : Set (ι → F)), IsCompact K →
      ∀ c B : ℝ, 0 < c → 0 < B → ∃ C : ℝ, 0 < C ∧
        ∀ (absolute : Ω → Bool) (φ : (ι → F) → ℂ), Measurable φ → (∀ x ∈ K, ‖φ x‖ ≤ B) →
        ∀ p : Ω → (ι → F) → ℝ, PolynomialMinorants K D c B p →
          IntegrableOn (logIntegrand absolute φ p) K μ ∧
          ∀ (q : Ω → (ι → F) → ℝ) (t : ℝ), PolynomialMinorants K D c B q → 0 ≤ t →
            (∀ x ∈ K, ∀ ω, p ω x = q ω x ∨ (p ω x ≤ t ∧ q ω x ≤ t)) →
              ‖(∫ x in K, logIntegrand absolute φ p x ∂μ) -
                (∫ x in K, logIntegrand absolute φ q x ∂μ)‖ ≤ C * t ^ e

def LogIntegralsStatement : Prop := LogWeightStatement ∧ LogIntegralEstimateStatement.{u}

end Langlands.Endoscopy.Weighted
