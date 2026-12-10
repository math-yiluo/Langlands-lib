import Langlands.Representation.Archimedean.CompactTestApproximation
import Langlands.Representation.Archimedean.HarishChandraCentralTestTransposition

/-! # Central test operators commute with compact left averaging -/

noncomputable section

open Langlands.Analysis MeasureTheory
open scoped ContDiff Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
  {K : Subgroup G} [CompactSpace K] (ν : Measure K) [IsFiniteMeasure ν]

local notation "I" => 𝓘(ℝ, E)
local notation "U" => UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra I G)
local notation "Test" => ManifoldTestFunction I G
local notation "D" => rightRegularTestEnvelopingAction (E := E) (G := G)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

/-- The left regular action of the center of the enveloping algebra on tests. -/
def leftRegularCentralTestAction :
    Subalgebra.center ℂ U →ₐ[ℂ] Module.End ℂ Test :=
  (leftRegularTestEnvelopingAction I).comp (Subalgebra.center ℂ U).val

/-- Every operator from the right regular enveloping action commutes with
compact left averaging. -/
theorem rightRegularTestEnvelopingAction_commute_leftAverage (a : C(K, ℂ)) (z : U) :
    Commute (D z) (compactLeftAverageTestOp I ν a) := by
  let B := compactLeftAverageTestOp I ν a
  change Commute (D z) B
  induction z using InfinitesimalCharacter.envInduction with
  | algebraMap c =>
    rw [AlgHom.commutes]
    exact Algebra.commutes c B
  | add z₁ z₂ h₁ h₂ =>
    rw [map_add]
    exact h₁.add_left h₂
  | mul z₁ z₂ h₁ h₂ =>
    rw [map_mul]
    exact h₁.mul_left h₂
  | ι X =>
    induction X using TensorProduct.inductionOn with
    | add X Y hX hY =>
      rw [map_add, map_add]
      exact hX.add_left hY
    | tmul c X =>
      have hgen : D (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) =
          c • leftInvariantTestDerivative I X := by
        apply LinearMap.ext
        intro f
        apply Subtype.ext
        funext g
        exact rightRegularTestEnvelopingAction_ι_tmul c X f g
      rw [hgen, Algebra.smul_def]
      have hc : Commute (algebraMap ℂ (Module.End ℂ Test) c) B := Algebra.commutes c B
      exact hc.mul_left (leftInvariantTestDerivative_commute_leftAverage I ν a X)

/-- If the adjoint action is inner on the complex Lie algebra, a central
operator from the left regular enveloping action commutes with compact
left averaging. -/
theorem leftRegularTestEnvelopingAction_leftAverage_of_central
    (hInner : HasInnerComplexAdjoint (G := G) I) (z : Subalgebra.center ℂ U)
    (f : Test) (a : C(K, ℂ)) :
    leftRegularCentralTestAction z (leftAverageManifoldTest I ν f a) =
      leftAverageManifoldTest I ν (leftRegularCentralTestAction z f) a := by
  have hz (u : U) : Commute z.val u := ((Subalgebra.mem_center_iff.mp z.property) u).symm
  change leftRegularTestEnvelopingAction I z.val (leftAverageManifoldTest I ν f a) =
    leftAverageManifoldTest I ν (leftRegularTestEnvelopingAction I z.val f) a
  rw [leftEnveloping_eq_rightEnveloping_transpose_of_central hInner z.val hz,
    leftEnveloping_eq_rightEnveloping_transpose_of_central hInner z.val hz]
  exact LinearMap.congr_fun
    (rightRegularTestEnvelopingAction_commute_leftAverage ν a
      (ComplexLinkedLanglandsQuotientDuality.tr z.val)).eq f

end Langlands.Archimedean
