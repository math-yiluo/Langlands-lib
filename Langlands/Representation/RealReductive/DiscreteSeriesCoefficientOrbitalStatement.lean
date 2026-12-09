import Langlands.Representation.RealReductive.NormalizedInverseCoefficient
import Langlands.Representation.RealReductive.OrbitalIntegral
import Langlands.Representation.RealReductive.Regular

noncomputable section

open MeasureTheory
open Langlands.Archimedean (linearRepresentation)
open Langlands.TraceFormula (twistedOrbitFunction)

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- For the normalized inverse coefficient of a discrete series, ordinary orbital integrals
at regular elements converge absolutely and vanish at nonelliptic regular elements. On the
elliptic regular set the conjugacy integrals over `⁰G` converge absolutely and are continuous,
with the integrals of the absolute values bounded on compact subsets. -/
def DiscreteSeriesCoefficientOrbitalStatement : Prop :=
  R.IsInnerType →
  ∀ (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ (π : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ)
    (ω : Subgroup.center G →* ℂˣ),
    π.IsIrreducible → IsDiscreteSeries R π μ →
    (∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (↑((χ a)⁻¹) : ℂ) • x) →
    HasCentralCharacter R (linearRepresentation π.action) ω →
    ∀ (x : π.Space) (d : ℝ), R.IsNormalizedInverseCoefficient π μ x d →
    let b := R.normalizedInverseCoefficient π x d
    let V : Set R.zeroGroup := {y | R.IsEllipticRegular (y : G)}
    let kernel := fun (x y : R.zeroGroup) => b (x⁻¹ * y⁻¹ * x)
    (∀ (γ : R.zeroGroup), R.IsRegular (γ : G) → ∀ measures : OrbitalMeasureData μ γ,
      Integrable (twistedOrbitFunction (MonoidHom.id R.zeroGroup) γ b) measures.quotient) ∧
    ((∀ y ∈ V, Integrable (fun x => kernel x y) μ) ∧
      (∀ C ⊆ V, IsCompact C → ∃ M : ℝ, ∀ y ∈ C, (∫ x, ‖kernel x y‖ ∂μ) ≤ M) ∧
      ContinuousOn (fun y => ∫ x, kernel x y ∂μ) V) ∧
    (∀ (γ : R.zeroGroup), R.IsRegular (γ : G) → ¬ R.IsEllipticRegular (γ : G) →
      ∀ measures : OrbitalMeasureData μ γ, orbitalIntegralOn measures b = 0)

end Langlands.RealReductive
