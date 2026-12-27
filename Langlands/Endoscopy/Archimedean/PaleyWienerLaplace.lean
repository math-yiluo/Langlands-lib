import Langlands.Analysis.CompactHeightLaplace
import Langlands.Endoscopy.Archimedean.PaleyWienerDivision

/-! # Full Paley–Wiener estimates for the Fourier–Laplace transform -/

noncomputable section
namespace Langlands.Endoscopy.Archimedean.PW

open Langlands.Analysis Metric

/-- The transform of a smooth function supported in a ball satisfies all
scalar estimates at the radius of the ball. At any positive radius there
is such a transform with value one at the origin. -/
def PaleyWienerLaplaceStatement : Prop :=
  ∀ (n : ℕ) (r : ℝ), 0 < r →
    (∀ f : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ (⊤ : ℕ∞) f →
      tsupport f ⊆ closedBall 0 r →
      IsSlice r (fun z : Parameter n => compactHeightLaplace f z.ofLp)) ∧
    ∃ f : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      tsupport f ⊆ closedBall 0 r ∧ compactHeightLaplace f 0 = 1

end Langlands.Endoscopy.Archimedean.PW
