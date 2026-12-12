import Langlands.Representation.RealReductive.TwistedOrbitalCommutatorStatement

/-! # Orbital integrals of regularized distributions and the twisted cocentre -/

namespace Langlands.RealReductive

open Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory

set_option autoImplicit false

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- An orbit functional composed with a linear regularization respecting left and right
convolution vanishes on the twisted commutator subgroup of the distribution algebra. -/
def TwistedOrbitalMultiplierCocentreStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (θ : R.SmoothKAutomorphism), Function.Involutive θ.toMulEquiv →
  ∀ δ : G, IsClosed (twistedClass (⊤ : Subgroup G) θ.toMulEquiv δ) →
    letI : MeasurableSpace (LeftQuotient (twistedCentralizer θ.toMulEquiv δ)) := borel _
    ∀ ν : Measure (LeftQuotient (twistedCentralizer θ.toMulEquiv δ)),
      IsFiniteMeasureOnCompacts ν →
      (∀ g : G, MeasurePreserving (rightTranslate (twistedCentralizer θ.toMulEquiv δ) g) ν ν) →
    ∀ M : R.kFiniteDistributionAlgebra →ₗ[ℂ] R.biKFiniteTestFunctions,
      (∀ a b : R.kFiniteDistributionAlgebra,
        (M (a * b) : G → ℂ) = R.leftConvolution a (M b) ∧
        (M (b * a) : G → ℂ) = R.rightConvolution (M b) a) →
    ∀ d ∈ Langlands.twistedCommutatorSubgroup R.kFiniteDistributionAlgebra
        θ.distributionTransport,
      twistedOrbitalIntegral θ.toMulEquiv δ ν (M d) = 0

end Langlands.RealReductive
