import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Basic
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.SphericalFunction
import Langlands.Representation.RealReductive.Tempered

noncomputable section

open MeasureTheory
open Langlands.Archimedean (kFiniteVectors linearRepresentation)
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- The coefficient of two `K`-finite vectors of an irreducible discrete series with
continuous scalar `A_G`-action obeys the order-zero Harish-Chandra Schwartz estimates on `⁰G`.
The seminorm includes the weight `Ξ⁻¹ (1 + σ)^r`, for `Ξ` the spherical function and `σ`
the Cartan length. -/
def DiscreteSeriesCoefficientDecayStatement : Prop :=
  R.IsInnerType →
  ∀ (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ (π : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ),
    π.IsIrreducible → IsDiscreteSeries R π μ → Continuous χ →
  (∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ) • x) →
  ∀ x ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact,
  ∀ y ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact,
  ∀ r : ℝ, 0 ≤ r →
    HarishChandraSchwartz.nu
      (fun g : R.zeroGroup => RealReductiveGroup.sphericalXi d (g : G))
      (fun g : R.zeroGroup => R.cartanLength (g : G))
      r (fun g : R.zeroGroup => ⟪x, π.action (g : G) y⟫_ℂ) < ⊤

end Langlands.RealReductive
