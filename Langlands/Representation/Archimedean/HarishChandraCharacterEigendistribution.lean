import Langlands.Representation.Archimedean.HarishChandraCharacterDistribution
import Langlands.Representation.Archimedean.HarishChandraEnvelopingAdjoint
import Langlands.Representation.Archimedean.HarishChandraIntegratedEnvelopingAction
import Langlands.Representation.Archimedean.HarishChandraUnimodular

/-! # The trace character as an invariant eigendistribution -/

noncomputable section

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Geometry.Manifold MeasureTheory
open scoped ContDiff Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔘" => UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra I G)

/-- An invariant distribution with a scalar eigen-equation for every
central element of the complex enveloping algebra. -/
def IsHarishChandraInvariantEigendistribution (D : ManifoldTestFunction I G →ₗ[ℂ] ℂ) : Prop :=
  IsConjugationInvariantDistribution I D ∧
    ∀ z : 𝔘, (∀ a, Commute z a) → ∃ c : ℂ, ∀ f : ManifoldTestFunction I G,
      D (leftRegularTestEnvelopingAction I z f) = c * D f

variable [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}
  (π : IrreducibleUnitaryHilbertRepresentation G K) (μ : Measure G) [μ.IsHaarMeasure]

/-- On a group of the Harish-Chandra class, trace-class integrated actions
define an invariant eigendistribution. -/
theorem IrreducibleUnitaryHilbertRepresentation.isHarishChandraInvariantEigendistribution_characterTraceLinear
    (hG : IsHarishChandraClass (G := G) I)
    (hTrace : ∀ f, IsTraceClass (π.integratedAction I μ f)) :
    IsHarishChandraInvariantEigendistribution I (π.characterTraceLinear I μ hTrace) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine ⟨⟨π.isDistribution_characterTraceLinear I μ hTrace, fun g f => ?_⟩, fun z hz => ?_⟩
  · exact operatorTrace_conjugate_of_harishChandraClass I hG μ π g f (hTrace f)
  · have hInner : HasInnerComplexAdjoint (G := G) I := hG.2.2.1
    have hAdj (g : G) : ∃ φ : 𝔘 →ₐ[ℂ] 𝔘,
        (∀ (c : ℂ) (X : GroupLieAlgebra I G),
          φ (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) =
            UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] groupTangentConjugation I g X)) ∧ φ z = z :=
      ⟨adjointEnveloping I g, adjointEnveloping_ι_tmul I g,
        adjointEnveloping_fixes_center I hInner g z hz⟩
    exact π.exists_operatorTrace_enveloping_eigenvalue I μ hTrace z hAdj

end Langlands.Archimedean
