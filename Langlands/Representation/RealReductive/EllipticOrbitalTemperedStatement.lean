import Langlands.Representation.RealReductive.OrbitalIntegral
import Langlands.Representation.RealReductive.Regular
import Langlands.Representation.RealReductive.Schwartz

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

/-- Uniform temperedness of elliptic regular conjugation integrals on nonnegative
compactly supported Schwartz tests. The finite family of seminorms is independent
of the compact set. Derived from the compact Cartan case of Harish-Chandra
(1975), §17, Theorem 1, printed pp. 145–146, with the transfer explained in the text. -/
def EllipticOrbitalTemperedStatement : Prop :=
  R.IsInnerType →
  ∀ (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∃ (n : ℕ) (left right : Fin n → List R.zeroGroupLieAlgebra) (s : Fin n → ℝ),
    ∀ C : Set R.zeroGroup, C ⊆ {y | R.IsEllipticRegular (y : G)} → IsCompact C →
    ∃ B : ℝ≥0, ∀ y ∈ C, ∀ f : R.zeroGroup → ℝ, (∀ g, 0 ≤ f g) → HasCompactSupport f →
      RealReductiveGroup.schwartzSpace d (fun g => (f g : ℂ)) →
      (∫⁻ x, ENNReal.ofReal (f (x⁻¹ * y * x)) ∂μ) ≤
        (B : ℝ≥0∞) * ∑ i, RealReductiveGroup.schwartzDerivativeSeminorm d (left i) (right i)
          (s i) (fun g => (f g : ℂ))

end Langlands.RealReductive
