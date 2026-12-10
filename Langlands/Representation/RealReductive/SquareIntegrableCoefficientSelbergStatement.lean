import Langlands.Representation.RealReductive.AnalyticMatrixCoefficientStatement
import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.OrbitalIntegral
import Langlands.Representation.RealReductive.Regular

/-!
# The Selberg principle for square-integrable `K`-finite, `Z(𝔤_ℂ)`-finite coefficients

The vanishing of the orbital integrals of a square-integrable function which is `K`-finite
on both sides and finite under the centre of the enveloping algebra at the semisimple elements
that are not elliptic, after Harish-Chandra 1966, §33, Theorem 11, printed p. 78 (connected
groups with reductive Lie algebra and compact `K`, §7, p. 15, acceptable from §17, p. 32 on)
and Harish-Chandra 1975, §18, Theorem 1, printed p. 147, with
its proof (cusp forms on his class of groups). It is stated at the regular elements of `⁰G`
for the coefficients of a representation of a real reductive group of inner type that is
unitary on `K`; on this scope it is derived, and the Markdown sketches the transfer. This
module states the proposition and does not prove it.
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
  (R : RealReductiveGroup 𝔸 G)

/-- Let `π` be a Hilbert representation of `G` whose restriction to `K` preserves the inner
product, and let `dπ` be an action of `𝔤_ℂ` on the smooth `K`-finite vectors that agrees with
the derivative of `π` on `1 ⊗ 𝔤`. Let `x` be a `K`-finite vector and `y` a smooth `K`-finite
vector whose span under `Z(𝔤_ℂ)` is finite-dimensional. If the coefficient
`g ↦ ⟪x, π(g) y⟫` is square integrable on `⁰G`, its orbital integrals vanish at every regular
element of `⁰G` that is not elliptic, for every choice of orbital measures. -/
def SquareIntegrableCoefficientSelbergStatement : Prop :=
  R.IsInnerType →
  ∀ (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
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
  ∀ γ : R.zeroGroup, R.IsRegular (γ : G) → ¬ R.IsEllipticRegular (γ : G) →
  ∀ measures : OrbitalMeasureData μ γ,
    orbitalIntegralOn measures (fun g : R.zeroGroup => ⟪x, π.action (g : G) y⟫_ℂ) = 0

end Langlands.RealReductive
