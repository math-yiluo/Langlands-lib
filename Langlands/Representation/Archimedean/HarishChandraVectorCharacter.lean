import Langlands.Representation.Archimedean.HarishChandraToralBound
import Langlands.Representation.Archimedean.HarishChandraSplitBoundExtension
import Langlands.Representation.RealReductive.CartanExponentialRegularTrace

/-! # The regular character in a vector space model -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped ContDiff Manifold

namespace Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}

local notation "I" => 𝓘(ℝ, E)

/-- The trace has the split-point bounds in a vector space model. -/
theorem hasSplitRegularTraceBounds_vector (hclass : IsHarishChandraClass (G := G) I)
    (μ : Measure G) [μ.IsHaarMeasure] (π : IrreducibleUnitaryHilbertRepresentation G K) :
    π.HasSplitRegularTraceBounds I μ := by
  intro hTrace Θ hΘ a ha
  have hD := π.isHarishChandraInvariantEigendistribution_characterTraceLinear I μ hclass hTrace
  have hb := IsSmoothHaarRepresentativeOn.hasLocalCartanExponentialBound μ hclass hD hΘ
  apply HasToralExponentialBounds.localRegularDiscriminantBound I hclass μ hD.1 hΘ a ha
  intro C hCa hC hd
  exact hb C a hCa hC hd

/-- Existence of a regular trace character for groups modeled directly on
a finite-dimensional real normed vector space. -/
theorem exists_regularCharacterFunction_vector (hclass : IsHarishChandraClass (G := G) I)
    (hK : IsCompact (K : Set G)) (μ : Measure G) [μ.IsHaarMeasure]
    (π : IrreducibleUnitaryHilbertRepresentation G K) :
    ∃ Θ : G → ℂ, π.IsRegularCharacterFunction I μ Θ :=
  π.exists_regularCharacterFunction_of_splitRegularTraceBounds I hclass hK μ
    (π.hasSplitRegularTraceBounds_vector hclass μ)

end Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation
