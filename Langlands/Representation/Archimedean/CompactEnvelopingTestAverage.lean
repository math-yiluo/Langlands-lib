import Langlands.Representation.Archimedean.CentralTestAverage
import Langlands.Representation.Archimedean.CompactTestApproximation
import Langlands.Representation.Archimedean.HarishChandraCentralTestTransposition

noncomputable section

open Langlands.Analysis Langlands.Geometry.Manifold MeasureTheory UniversalEnvelopingAlgebra
open scoped ContDiff Manifold TensorProduct

namespace Langlands.Archimedean

open ComplexLinkedLanglandsQuotientDuality (tr)
open InfinitesimalCharacter (envInduction)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
  {K : Subgroup G} [CompactSpace K] (ν : Measure K) [IsFiniteMeasure ν]

local notation "I" => 𝓘(ℝ, E)
local notation "Test" => ManifoldTestFunction I G
local notation "U" => UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra I G)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

/-- For an inner complex adjoint action, left differentiation by a central
enveloping element commutes with compact left averaging. -/
theorem leftRegularTestEnvelopingAction_leftAverage_of_commute
    (hInner : HasInnerComplexAdjoint (G := G) I) (z : U) (hz : ∀ w, Commute z w)
    (f : Test) (a : C(K, ℂ)) :
    leftRegularTestEnvelopingAction I z (leftAverageManifoldTest I ν f a) =
      leftAverageManifoldTest I ν (leftRegularTestEnvelopingAction I z f) a := by
  rw [leftEnveloping_eq_rightEnveloping_transpose_of_central hInner z hz,
    leftEnveloping_eq_rightEnveloping_transpose_of_central hInner z hz f]
  exact LinearMap.congr_fun (rightRegularTestEnvelopingAction_commute_leftAverage ν a (tr z)).eq f

end Langlands.Archimedean
