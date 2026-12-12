import Langlands.Representation.RealReductive.CasimirProfileDivisionStatement
import Langlands.Representation.RealReductive.KFiniteMultiplierEnvelopingStatement
import Langlands.Representation.RealReductive.TwistedOrbitalMultiplierCocentreStatement

/-! # Vanishing of a regularized orbital integral at a Casimir transform zero -/

namespace Langlands.RealReductive

open Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory

set_option autoImplicit false

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Suppose the Casimir derivative of a compact density equals `w` times the density in the
additive twisted cocentre. A multiplier satisfying the convolution and Casimir identities
of (M2) has zero twisted orbital integral on the regularized density if its transform vanishes
at `w`. -/
def TwistedOrbitalProfileVanishingStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (θ : R.SmoothKAutomorphism), Function.Involutive θ.toMulEquiv →
  ∀ δ : G, IsClosed (twistedClass (⊤ : Subgroup G) θ.toMulEquiv δ) →
    letI : MeasurableSpace (LeftQuotient (twistedCentralizer θ.toMulEquiv δ)) := borel _
    ∀ ν : Measure (LeftQuotient (twistedCentralizer θ.toMulEquiv δ)),
      IsFiniteMeasureOnCompacts ν →
      (∀ g : G, MeasurePreserving (rightTranslate (twistedCentralizer θ.toMulEquiv δ) g) ν ν) →
    ∀ (Ω : R.envelopingCenter) (w : ℂ)
      (M : CasimirMultiplier → R.kFiniteDistributionAlgebra →ₗ[ℂ] R.biKFiniteTestFunctions),
      (∀ α a b, (M α (a * b) : G → ℂ) = R.leftConvolution a (M α b) ∧
        (M α (b * a) : G → ℂ) = R.rightConvolution (M α b) a) →
      (∀ β α : CasimirMultiplier,
        (∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
          α.transform (χ Ω) = (χ Ω - w) * β.transform (χ Ω)) →
        ∀ a, (M α a : G → ℂ) =
          R.leftConvolution (R.envelopingTestAction Ω.val) (M β a) - w • (M β a : G → ℂ)) →
    ∀ h : G → ℂ, R.IsKFiniteDensity h →
    ∀ a b : R.kFiniteDistributionAlgebra,
      a.val = R.densityOperator h →
      b.val = R.envelopingTestAction Ω.val * a.val →
      b - w • a ∈ Langlands.twistedCommutatorSubgroup R.kFiniteDistributionAlgebra
        θ.distributionTransport →
    ∀ α : CasimirMultiplier, α.transform w = 0 →
      twistedOrbitalIntegral θ.toMulEquiv δ ν (M α a) = 0

end Langlands.RealReductive
