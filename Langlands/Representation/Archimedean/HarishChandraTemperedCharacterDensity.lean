import Langlands.Analysis.ManifoldTestDistribution
import Langlands.Analysis.OperatorTrace
import Langlands.Geometry.Manifold.SmoothGroupConjugationLie
import Langlands.Representation.Archimedean.HarishChandraClass
import Langlands.Representation.FiniteVectors
import Langlands.Representation.Unitary.TestFunctionOperators

/-! # Ordinary tempered-character density on real Lie groups with compact centre -/

noncomputable section

open Function MeasureTheory
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Geometry.Manifold
open scoped ContDiff InnerProductSpace Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uE uH uG uV

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type uG} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

/-- Pull a smooth compactly supported test back by conjugation by `g`. -/
def conjugateManifoldTest (g : G) (f : ManifoldTestFunction I G) : ManifoldTestFunction I G := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine ⟨fun x => (f : G → ℂ) (g * x * g⁻¹), f.contMDiff.comp (contMDiff_conjugation I g), ?_⟩
  exact f.hasCompactSupport.comp_homeomorph
    ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹))

/-- An ordinary invariant distribution on `G`, with continuity on smooth tests. -/
def IsConjugationInvariantDistribution (D : ManifoldTestFunction I G →ₗ[ℂ] ℂ) : Prop :=
  ManifoldTestFunction.IsDistribution D ∧ ∀ g f, D (conjugateManifoldTest I g f) = D f

/-- A jointly continuous irreducible unitary Hilbert representation, admissible on `K`. -/
structure IrreducibleUnitaryHilbertRepresentation (G : Type uG) [Group G] [TopologicalSpace G]
    (K : Subgroup G) where
  /-- The Hilbert space of the representation. -/
  Space : Type uV
  [normedAddCommGroup : NormedAddCommGroup Space]
  [innerProductSpace : InnerProductSpace ℂ Space]
  [completeSpace : CompleteSpace Space]
  /-- The action of the whole group. -/
  action : G →* (Space →L[ℂ] Space)
  continuous_action : IsContinuousRepresentation action
  unitary (g : G) (x y : Space) : ⟪action g x, action g y⟫_ℂ = ⟪x, y⟫_ℂ
  irreducible : IsTopologicallyIrreducible action
  admissible : IsAdmissible action K

attribute [instance] IrreducibleUnitaryHilbertRepresentation.normedAddCommGroup
  IrreducibleUnitaryHilbertRepresentation.innerProductSpace
  IrreducibleUnitaryHilbertRepresentation.completeSpace

variable [FiniteDimensional ℝ E]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

namespace IrreducibleUnitaryHilbertRepresentation

variable {K : Subgroup G} (π : IrreducibleUnitaryHilbertRepresentation.{uG, uV} G K)

/-- The restriction of the Hilbert action to `K`, regarded as linear maps. -/
abbrev restrictToCompact : Representation ℂ K π.Space :=
  (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π.action).comp K.subtype

/-- The subrepresentation of vectors whose actual `K`-orbits have finite-dimensional spans. -/
abbrev finitePart := FiniteVectors.subrepresentation π.restrictToCompact

/-- The actual compact action on the finite vectors. -/
abbrev compactAction : Representation ℂ K π.finitePart.toSubmodule :=
  π.finitePart.toRepresentation

/-- An action of the complexified Lie algebra on the actual finite vectors differentiates
smooth Hilbert orbit maps and transforms covariantly under the compact action. The derivative
condition uses all curves through the identity, including real one-parameter subgroups. -/
def IsDifferentiatedAction
    (dπ : ComplexGroupLieAlgebra I G →ₗ⁅ℂ⁆ Module.End ℂ π.finitePart.toSubmodule) : Prop :=
  (∀ v : π.finitePart.toSubmodule, IsSmoothVector I π.action (v : π.Space)) ∧
  (∀ (c : ℝ → G) (X : GroupLieAlgebra I G), c 0 = 1 →
    MDifferentiableAt 𝓘(ℝ, ℝ) I c 0 → mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ) = X →
    ∀ v : π.finitePart.toSubmodule,
      HasDerivAt (fun t : ℝ => π.action (c t) (v : π.Space))
        (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) v : π.Space) 0) ∧
  ∀ (k : K) (X : ComplexGroupLieAlgebra I G) (v : π.finitePart.toSubmodule),
    π.compactAction k (dπ X v) = dπ (complexGroupAdjoint I (k : G) X) (π.compactAction k v)

variable [MeasurableSpace G]

/-- Temperedness by the `L^p` criterion on the whole group in the compact-centre case. -/
def IsTempered (μ : Measure G) : Prop :=
  ∀ p : ℝ, 2 < p → ∀ v w : π.finitePart.toSubmodule,
    MemLp (fun g : G => ⟪(v : π.Space), π.action g (w : π.Space)⟫_ℂ) (ENNReal.ofReal p) μ

variable [T2Space G] [SecondCountableTopology G] [BorelSpace G]

/-- The bounded integrated action of a smooth compactly supported test. -/
def integratedAction (μ : Measure G) [μ.IsHaarMeasure] (f : ManifoldTestFunction I G) :
    π.Space →L[ℂ] π.Space := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  letI : LocallyCompactSpace H := I.locallyCompactSpace
  letI : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  exact TemperedComponent.testOp μ π.action π.continuous_action (f : G → ℂ)
    ⟨f.contMDiff.continuous.measurable,
      f.contMDiff.continuous.bounded_above_of_compact_support f.hasCompactSupport,
      f.hasCompactSupport⟩

/-- The integrated action on each vector is a Hilbert-space-valued Bochner integral. -/
theorem integratedAction_apply (μ : Measure G) [μ.IsHaarMeasure] (f : ManifoldTestFunction I G)
    (v : π.Space) : π.integratedAction I μ f v = ∫ g, (f : G → ℂ) g • π.action g v ∂μ := rfl

end IrreducibleUnitaryHilbertRepresentation

section Character

variable [T2Space G] [SecondCountableTopology G] [I.Boundaryless]
  [MeasurableSpace G] [BorelSpace G]
  (K : Subgroup G) (μ : Measure G) [μ.IsHaarMeasure]

/-- An invariant distribution which is the trace character of a tempered Hilbert realization.
The Hilbert space can be chosen in universe zero. -/
def IsTemperedCharacter (D : ManifoldTestFunction I G →ₗ[ℂ] ℂ) : Prop :=
  IsConjugationInvariantDistribution I D ∧
    ∃ (π : IrreducibleUnitaryHilbertRepresentation.{uG, 0} G K)
      (dπ : ComplexGroupLieAlgebra I G →ₗ⁅ℂ⁆ Module.End ℂ π.finitePart.toSubmodule),
      π.IsDifferentiatedAction I dπ ∧ π.IsTempered μ ∧
      ∀ f : ManifoldTestFunction I G,
        IsTraceClass (π.integratedAction I μ f) ∧ D f = operatorTrace (π.integratedAction I μ f)

/-- The tempered characters as functions on tests, with the ambient product topology. -/
def temperedCharacterFunctions : Set (ManifoldTestFunction I G → ℂ) :=
  (fun D : ManifoldTestFunction I G →ₗ[ℂ] ℂ => (D : ManifoldTestFunction I G → ℂ)) ''
    {D | IsTemperedCharacter I K μ D}

end Character

/-- Bouaziz (1994), Corollary 3.3.2(c), on the whole group in the compact-centre case.
Every invariant distribution lies in the pointwise closure of the complex span of the
irreducible tempered characters for the chosen maximal compact subgroup and Haar measure. -/
def HarishChandraTemperedCharacterDensityStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (G : Type uG) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G],
    IsHarishChandraClass (G := G) I → IsCompact (Subgroup.center G : Set G) →
    ∀ (K : Subgroup G), IsCompact (K : Set G) →
      (∀ L : Subgroup G, IsCompact (L : Set G) → K ≤ L → L = K) →
      ∀ (μ : Measure G) [μ.IsHaarMeasure] (D : ManifoldTestFunction I G →ₗ[ℂ] ℂ),
        IsConjugationInvariantDistribution I D →
        (D : ManifoldTestFunction I G → ℂ) ∈
          closure (Submodule.span ℂ (temperedCharacterFunctions I K μ) :
            Set (ManifoldTestFunction I G → ℂ))

end Langlands.Archimedean
