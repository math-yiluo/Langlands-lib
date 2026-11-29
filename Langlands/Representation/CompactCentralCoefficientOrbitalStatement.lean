import Langlands.Representation.Smooth.Contragredient.Definitions
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Topology.Algebra.Group.Quotient

/-! # Coefficient orbital integrals on a compact central quotient -/

namespace Langlands.Representation

open MeasureTheory

/-- For a smooth finite-dimensional irreducible representation of a group
compact modulo its centre, averaging an inverse matrix coefficient on the
central quotient gives its value at the identity times the trace at the
inverse element, divided by the dimension. The quotient measure has mass one. -/
def CompactCentralCoefficientOrbitalStatement.{uG, uV} : Prop :=
  ∀ (G : Type uG) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
    let Q := G ⧸ Subgroup.center G
    letI : MeasurableSpace Q := borel Q
    ∀ [CompactSpace Q] (μ : Measure Q) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
      {V : Type uV} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : _root_.Representation ℂ G V), IsSmooth ρ → ρ.IsIrreducible →
      ∀ (γ : G) (v : V) (ℓ : SmoothDual ρ), ∃ c : Q → ℂ,
        (∀ x : G, c (QuotientGroup.mk x) = ℓ.val (ρ (x⁻¹ * γ * x)⁻¹ v)) ∧
        Integrable c μ ∧
        ∫ q, c q ∂μ = (Module.finrank ℂ V : ℂ)⁻¹ * ℓ.val v *
          LinearMap.trace ℂ V (ρ γ⁻¹)

end Langlands.Representation
