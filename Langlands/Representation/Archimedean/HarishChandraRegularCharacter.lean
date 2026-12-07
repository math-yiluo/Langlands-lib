import Langlands.Representation.Archimedean.HarishChandraRegularOrbitalMeasure
import Langlands.Representation.Archimedean.HarishChandraTemperedCharacterDensity

/-! # Harish-Chandra's regularity theorem for irreducible unitary characters -/

noncomputable section

open Function MeasureTheory Set
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Geometry.Manifold
open scoped ContDiff InnerProductSpace Manifold

set_option autoImplicit false

namespace Langlands.Archimedean

universe uE uH uG uV

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type uG} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

/-- An element is regular in the sense of Harish-Chandra when the generalized eigenspace of
`Ad(γ)` for the eigenvalue `1` has the least dimension among all elements of the group. -/
def IsHarishChandraRegular (γ : G) : Prop :=
  ∀ x : G, adjointGeneralizedFixedDimension I γ ≤ adjointGeneralizedFixedDimension I x

omit [LieGroup I ∞ G] in
/-- A regular semisimple element is regular in the sense of Harish-Chandra. -/
theorem IsRegularSemisimple.isHarishChandraRegular {γ : G} (hγ : IsRegularSemisimple I γ) :
    IsHarishChandraRegular I γ :=
  hγ.2

namespace IrreducibleUnitaryHilbertRepresentation

variable [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}

/-- A function representing the trace character of `π` for the Haar measure `μ`: it is
continuous on the regular set of Harish-Chandra, takes the central scalar of `π` out of
central translates, and for every smooth compactly supported test `f` the integrated operator
`π(f)` is trace class with trace `∫ f Θ dμ`. -/
def IsRegularCharacterFunction (π : IrreducibleUnitaryHilbertRepresentation.{uG, uV} G K)
    (μ : Measure G) [μ.IsHaarMeasure] (Θ : G → ℂ) : Prop :=
  ContinuousOn Θ {γ | IsHarishChandraRegular I γ} ∧
  (∀ (z : Subgroup.center G) (c : ℂ), (∀ v : π.Space, π.action z v = c • v) →
    ∀ g : G, Θ (z * g) = c * Θ g) ∧
  ∀ f : ManifoldTestFunction I G,
    Integrable (fun g => (f : G → ℂ) g * Θ g) μ ∧
    IsTraceClass (π.integratedAction I μ f) ∧
    operatorTrace (π.integratedAction I μ f) = ∫ g, (f : G → ℂ) g * Θ g ∂μ

end IrreducibleUnitaryHilbertRepresentation

/-- Harish-Chandra's regularity theorem for the characters of irreducible unitary
representations of real Lie groups of the Harish-Chandra class, admissible on a maximal
compact subgroup: the character is given by a function, continuous on the regular set,
against every Haar measure. -/
def HarishChandraRegularCharacterStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (G : Type uG) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G],
    IsHarishChandraClass (G := G) I →
    ∀ (K : Subgroup G), IsCompact (K : Set G) →
      (∀ L : Subgroup G, IsCompact (L : Set G) → K ≤ L → L = K) →
      ∀ (μ : Measure G) [μ.IsHaarMeasure]
        (π : IrreducibleUnitaryHilbertRepresentation.{uG, uV} G K),
        ∃ Θ : G → ℂ, π.IsRegularCharacterFunction I μ Θ

end Langlands.Archimedean
