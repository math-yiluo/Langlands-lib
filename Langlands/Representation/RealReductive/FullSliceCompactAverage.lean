import Langlands.Representation.Archimedean.CompactEnvelopingTestAverage
import Langlands.Representation.RealReductive.FullSliceEnvelopingTrace
import Langlands.Representation.RealReductive.RealReductiveHarishChandraClass

noncomputable section

open Langlands.Analysis Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
  UniversalEnvelopingAlgebra
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "K₀" => R.maximalCompact

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞
private local instance : LieGroup I (minSmoothness ℝ 3) G := R.lieGroup _

/-- Every element of the chart enveloping algebra lifts along the chart map. -/
theorem chartEnvelopingHom_surjective : Function.Surjective R.chartEnvelopingHom := by
  intro z
  induction z using InfinitesimalCharacter.envInduction with
  | algebraMap c => exact ⟨algebraMap ℂ U c, R.chartEnvelopingHom.commutes c⟩
  | ι X =>
    let e : R.complexLieAlgebra ≃ₗ[ℂ] ComplexGroupLieAlgebra I G :=
      R.expChartLieEquiv.toLinearEquiv.baseChange ℝ ℂ _ _
    refine ⟨ι ℂ (e.symm X), ?_⟩
    change (lift ℂ ((ι ℂ).comp R.complexChartLieHom)) (ι ℂ (e.symm X)) = _
    rw [lift_ι_apply, LieHom.comp_apply]
    exact congrArg (ι ℂ) (e.apply_symm_apply X)
  | mul z t hz ht =>
    obtain ⟨a, rfl⟩ := hz
    obtain ⟨b, rfl⟩ := ht
    exact ⟨a * b, map_mul _ _ _⟩
  | add z t hz ht =>
    obtain ⟨a, rfl⟩ := hz
    obtain ⟨b, rfl⟩ := ht
    exact ⟨a + b, map_add _ _ _⟩

variable [MeasurableSpace G] {χ : R.splitComponent →* ℂˣ}

set_option backward.isDefEq.respectTransparency false in
/-- Average compact left translates of a full slice test, linearly in the weight. -/
def fullSliceLeftAverage [BorelSpace G] (ν : Measure K₀) [IsFiniteMeasure ν]
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (f : TestFunction R χ) : C(K₀, ℂ) →ₗ[ℂ] TestFunction R χ :=
  letI : T2Space G := R.isEmbedding.t2Space
  letI : SecondCountableTopology G := R.secondCountableTopology
  let A : C(K₀, ℂ) →ₗ[ℂ] ManifoldTestFunction I G :=
    leftAverageManifoldTest I (K := R.maximalCompact) ν (R.fullSliceManifoldTest h₀ hs f)
  { toFun := fun a => ⟨(A a).val, (R.mem_testFunction_of_fullSlice h₀ hs).mpr (A a).property⟩
    map_add' := fun a b =>
      Subtype.ext (congrArg (fun q : ManifoldTestFunction I G => q.val) (A.map_add a b))
    map_smul' := fun c a =>
      Subtype.ext (congrArg (fun q : ManifoldTestFunction I G => q.val) (A.map_smul c a)) }

/-- The weight's left translates yield the corresponding left translates of the average. -/
theorem fullSliceLeftAverage_leftRegular [BorelSpace G] (ν : Measure K₀) [IsFiniteMeasure ν]
    [ν.IsMulLeftInvariant]
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (f : TestFunction R χ) (a : C(K₀, ℂ)) (k : K₀) (g : G) :
    (R.fullSliceLeftAverage ν h₀ hs f (Langlands.CompactRepresentativeWeights.leftRegular k a)).val g =
      (R.fullSliceLeftAverage ν h₀ hs f a).val ((k : G)⁻¹ * g) := by
  let : T2Space G := R.isEmbedding.t2Space
  let := R.secondCountableTopology
  exact congrArg (fun q : ManifoldTestFunction I G => q.val g)
    (leftAverageManifoldTest_leftRegular I ν (R.fullSliceManifoldTest h₀ hs f) a k)

/-- Differentiation by a central enveloping element commutes with the full slice average. -/
theorem fullSliceEnvelopingTest_leftAverage [BorelSpace G] (ν : Measure K₀) [IsFiniteMeasure ν]
    (hR : R.IsInnerType)
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥) (z : R.envelopingCenter)
    (f : TestFunction R χ) (a : C(K₀, ℂ)) :
    R.fullSliceEnvelopingTest h₀ hs z.val (R.fullSliceLeftAverage ν h₀ hs f a) =
      R.fullSliceLeftAverage ν h₀ hs (R.fullSliceEnvelopingTest h₀ hs z.val f) a := by
  let : T2Space G := R.isEmbedding.t2Space
  let := R.secondCountableTopology
  have hz : ∀ t, Commute (R.chartEnvelopingHom z.val) t := by
    intro t
    obtain ⟨s, rfl⟩ := R.chartEnvelopingHom_surjective t
    have h : Commute z.val s := (Subalgebra.mem_center_iff.mp z.property s).symm
    exact h.map R.chartEnvelopingHom
  apply Subtype.ext
  exact congrArg (fun q : ManifoldTestFunction I G => q.val)
    (leftRegularTestEnvelopingAction_leftAverage_of_commute ν
      (R.hasInnerComplexAdjoint hR) _ hz (R.fullSliceManifoldTest h₀ hs f) a)

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- Integration of the average composes the integrated test with the weighted orbit operator. -/
theorem integratedOperator_fullSliceLeftAverage
    [BorelSpace G] (ν : Measure K₀) [IsFiniteMeasure ν]
    (π : HilbertRepresentation.{v, w} G) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (f : TestFunction R χ) (a : C(K₀, ℂ)) :
    integratedOperator π μ (R.fullSliceLeftAverage ν h₀ hs f a) =
      (compactWeightedOrbit ν π.action π.continuous_action
        ⟨Subtype.val, continuous_subtype_val⟩ a).comp (integratedOperator π μ f) := by
  let : T2Space G := R.isEmbedding.t2Space
  let := R.secondCountableTopology
  let e := R.fullSliceEquiv h₀
  let m := μ.map e
  let : m.IsHaarMeasure := e.isHaarMeasure_map μ
  let B := integratedManifoldTestAction I π.action π.continuous_action m
  let F := R.fullSliceManifoldTest h₀ hs f
  have hmap (p : ManifoldTestFunction I G) (x : π.Space) :
      B p x = ∫ g : R.zeroGroup, p.val (g : G) • π.action (g : G) x ∂μ := by
    change integratedManifoldTestAction I π.action π.continuous_action m p x = _
    rw [integratedManifoldTestAction_apply]
    exact e.toHomeomorph.measurableEmbedding.integral_map (μ := μ)
      (fun g : G => p.val g • π.action g x)
  have hf : B F = integratedOperator π μ f :=
    ContinuousLinearMap.ext fun x => hmap F x
  have hA : B (leftAverageManifoldTest I ν F a) =
      integratedOperator π μ (R.fullSliceLeftAverage ν h₀ hs f a) :=
    ContinuousLinearMap.ext fun x => hmap (leftAverageManifoldTest I ν F a) x
  rw [← hA, ← hf]
  exact integratedManifoldTestAction_leftAverageManifoldTest I ν
    π.action π.continuous_action m F a

end Langlands.RealReductive.RealReductiveGroup
