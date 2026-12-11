import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Basic
import Langlands.Representation.RealReductive.AnalyticMatrixCoefficientStatement
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.SphericalFunction
import Langlands.Representation.RealReductive.HarishChandraModule

/-!
# Schwartz estimates for square-integrable `K`-finite, `Z(𝔤_ℂ)`-finite coefficients

Harish-Chandra's theorem that a square-integrable function on a connected semisimple Lie group
which is `K`-finite on both sides and finite under the centre of the enveloping algebra lies in
the Schwartz space (Harish-Chandra 1966, §33, Lemma 65 and Corollary 1, printed p. 77), stated
for the coefficients of a representation of a linear real reductive group of inner type that is
unitary on `K`, with the order-zero seminorms of `Langlands.HarishChandraSchwartz.nu` on `⁰G`.
This module states the proposition and does not prove it.
-/

noncomputable section

open MeasureTheory
open Langlands.Archimedean (kFiniteVectors linearRepresentation)
open scoped InnerProductSpace TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup]

/-- Let `π` be a Hilbert representation of `G` whose restriction to `K` preserves the inner
product, and let `dπ` be an action of `𝔤_ℂ` on the smooth `K`-finite vectors that agrees with
the derivative of `π` on `1 ⊗ 𝔤`. Let `x` be a `K`-finite vector and `y` a smooth `K`-finite
vector whose span under `Z(𝔤_ℂ)` is finite-dimensional. If the coefficient
`g ↦ ⟪x, π(g) y⟫` is square integrable on `⁰G`, it obeys the order-zero Harish-Chandra
Schwartz estimates on `⁰G`. The seminorm includes the weight `Ξ⁻¹ (1 + σ)^r`, for `Ξ` the
spherical function and `σ` the Cartan length. -/
def SquareIntegrableCoefficientDecayStatement [BorelSpace R.zeroGroup] : Prop :=
  R.IsInnerType →
  ∀ (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ (π : HilbertRepresentation.{v, w} G),
  (∀ (k : R.maximalCompact) (v w : π.Space),
    ⟪π.action (k : G) v, π.action (k : G) w⟫_ℂ = ⟪v, w⟫_ℂ) →
  ∀ (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)),
  (∀ (X : R.lieAlgebra) (v : harishChandraSpace R π.toFrechet),
    (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) v : π.toFrechet.Space) = lieDerivativeFrechet R π.toFrechet X v) →
  ∀ x ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact,
  ∀ (y : π.Space) (hy : y ∈ harishChandraSpace R π.toFrechet),
    IsEnvelopingCenterFinite R dπ ⟨y, hy⟩ →
    MemLp (fun g : R.zeroGroup => ⟪x, π.action (g : G) y⟫_ℂ) 2 μ →
  ∀ r : ℝ, 0 ≤ r →
    HarishChandraSchwartz.nu
      (fun g : R.zeroGroup => RealReductiveGroup.sphericalXi d (g : G))
      (fun g : R.zeroGroup => R.cartanLength (g : G))
      r (fun g : R.zeroGroup => ⟪x, π.action (g : G) y⟫_ℂ) < ⊤

end Langlands.RealReductive
