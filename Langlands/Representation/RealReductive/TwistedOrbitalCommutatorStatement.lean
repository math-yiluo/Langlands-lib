import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra
import Langlands.TraceFormula.TwistedOrbital

/-!
# Twisted orbital integrals vanish on twisted commutators

For a smooth automorphism `θ` of `G` preserving `K`, an element `δ` whose `θ`-twisted class is
closed and a right-invariant measure on `I_δ \ G`, the twisted orbital integral at `δ` of
`a * ψ − ψ * θ_*(a)` is `0` for every `a ∈ R(𝔤, K)` and every test function `ψ`.
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.TraceFormula Langlands.QuotientIntegration MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Twisted orbital integrals vanish on twisted commutators** (design item S11.0a). Let `θ`
be a smooth automorphism of `G` preserving `K` and `δ ∈ G` an element whose `θ`-twisted class
`{x⁻¹ δ θ(x) | x ∈ G}` is closed, with twisted centralizer `I_δ`. Let `ν` be a measure on the
left coset space `I_δ \ G` (Borel σ-algebra) that is finite on compact sets and invariant under
the right translations by `G`. Then for every `a ∈ R(𝔤, K)` and every test function `ψ`,
`∫_{I_δ \ G} (a * ψ − ψ * θ_*(a))(x⁻¹ δ θ(x)) dν(x) = 0`. -/
def TwistedOrbitalCommutatorStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (θ : R.SmoothKAutomorphism) (δ : G),
    IsClosed (twistedClass (⊤ : Subgroup G) θ.toMulEquiv δ) →
    letI : MeasurableSpace (LeftQuotient (twistedCentralizer θ.toMulEquiv δ)) := borel _
    ∀ ν : Measure (LeftQuotient (twistedCentralizer θ.toMulEquiv δ)),
      IsFiniteMeasureOnCompacts ν →
      (∀ g : G, MeasurePreserving (rightTranslate (twistedCentralizer θ.toMulEquiv δ) g) ν ν) →
    ∀ (a : R.kFiniteDistributionAlgebra), ∀ ψ ∈ R.smoothTestFunctions,
      twistedOrbitalIntegral θ.toMulEquiv δ ν
        (R.leftConvolution a ψ - R.rightConvolution ψ (θ.distributionTransport a)) = 0

end Langlands.RealReductive
