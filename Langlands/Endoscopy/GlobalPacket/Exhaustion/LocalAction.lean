import Langlands.Endoscopy.GlobalPacket.Exhaustion.PureFactors
import Langlands.Analysis.OperatorTraceFiniteCompression
import Langlands.Representation.Unitary.IntegratedOperator
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Local Hilbert actions and traces on a common finite-dimensional image -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped Classical BoundedContinuousFunction

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe w

/-- A strongly continuous isometric action with a unit vector for forming
restricted products. Invariance is imposed separately at the relevant places. -/
structure LocalAction (G : Type) [Group G] [TopologicalSpace G] where
  H : Type w
  [add : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  ρ : G →* (H →L[ℂ] H)
  norm : ∀ g x, ‖ρ g x‖ = ‖x‖
  continuous : ∀ x, Continuous fun g => ρ g x
  unit : H
  norm_unit : ‖unit‖ = 1

attribute [instance] LocalAction.add LocalAction.inner LocalAction.complete

/-- Integrated operator, extended by zero off the integrable functions. -/
def LocalAction.act {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] (R : LocalAction.{w} G)
    (m : Measure G) (f : G → ℂ) : R.H →L[ℂ] R.H :=
  if h : Integrable f m then integratedIsometricAction m R.ρ R.norm
    (fun x => (R.continuous x).aestronglyMeasurable) f h else 0

/-- For each finite-dimensional subspace there is one bounded continuous
coefficient computing traces for all integrable tests with image in that subspace. -/
def LocalActionStatement : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] (R : LocalAction.{w} G) (m : Measure G),
    (∀ f, Integrable f m → Integrates m R.ρ f (R.act m f)) ∧
    ∀ U : Submodule ℂ R.H, FiniteDimensional ℂ U →
      ∃ φ : G →ᵇ ℂ, ∀ f, Integrable f m → (∀ y, R.act m f y ∈ U) →
        operatorTrace (R.act m f) = ∫ g, f g * φ g ∂m

end Langlands.Endoscopy.GlobalPacket.Exhaustion
