import Langlands.Endoscopy.GeometricTransfer.ArchStageComplete
import Langlands.Representation.RealReductive.ConjugationAverageSchwartz
import Langlands.Representation.RealReductive.SliceSchwartzTest
import Langlands.Representation.RealReductive.ZeroGroupHaar
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Semicontinuity.Basic

/-! # Continuity into the Harish-Chandra Schwartz space from test stages -/

noncomputable section
open Filter Topology TopologicalSpace
open scoped ContDiff ENNReal Manifold Uniformity
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchTest
open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {d : R.IwasawaCoordinates}

set_option maxHeartbeats 1000000

section Barrelled
variable {X : Type*} [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
  [ContinuousSMul ℂ X] [BarrelledSpace ℂ X]

/-- Point evaluations are continuous linear forms, without imposing a topology on
all functions on the group. -/
def EvaluationForms (F : X → R.zeroGroup → ℂ) : Prop :=
  ∀ g, ∃ l : X →L[ℂ] ℂ, ∀ x, l x = F x g

private theorem left_form {F : X → R.zeroGroup → ℂ}
    (hs : ∀ x, R.IsSmoothOnZeroGroup (F x)) (h : EvaluationForms (R := R) F)
    (Y : R.zeroGroupLieAlgebra) (g : R.zeroGroup) :
    ∃ l : X →L[ℂ] ℂ, ∀ x, l x = R.leftInvariantDerivative Y (F x) g := by
  unfold EvaluationForms at h
  choose L hL using h
  let c (t : ℝ) := g * R.zeroGroupExp (t • Y)
  let a (t : ℝ) := slope (fun r => L (c r)) 0 t
  have ha : Tendsto (fun t x => a t x) (𝓝[≠] (0 : ℝ))
      (𝓝 (fun x => R.leftInvariantDerivative Y (F x) g)) := by
    rw [tendsto_pi_nhds]
    intro x
    have hd : DifferentiableAt ℝ (fun r : ℝ => F x (c r)) 0 := by
      have hf := (hs x g).differentiableAt (by simp)
      have hY : HasDerivAt (fun r : ℝ => r • Y) Y 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
      exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hY (by simp)).differentiableAt
    apply (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).congr'
    exact Eventually.of_forall fun t => by
      simp only [a, slope_def_module, smul_apply, sub_apply, hL]
  exact ⟨continuousLinearMapOfTendsto a ha, fun _ => rfl⟩

theorem EvaluationForms.mixed {F : X → R.zeroGroup → ℂ} (h : EvaluationForms (R := R) F)
    (hs : ∀ x, R.IsSmoothOnZeroGroup (F x)) (l r : List R.zeroGroupLieAlgebra) :
    EvaluationForms (R := R) (fun x => R.mixedInvariantDerivative l r (F x)) := by
  induction l with
  | cons Y l ih =>
    exact left_form (fun x => (hs x).mixedInvariantDerivative R l r) ih Y
  | nil =>
    induction r with
    | nil => exact h
    | cons Y r ih =>
      intro g
      obtain ⟨L, hL⟩ := left_form (fun x => (hs x).mixedInvariantDerivative R [] r) ih
        (R.zeroAd g⁻¹ Y) g
      exact ⟨L, fun x => (hL x).trans (R.rightInvariantDerivative_eq_left Y _ g).symm⟩

/-- A linear Schwartz family on a barrelled space is continuous as soon as
its scalar evaluations are continuous. -/
theorem continuous_schwartz_of_eval (T : X →ₗ[ℂ] schwartzSubmodule d)
    (hc : ∀ g, Continuous (fun x => (T x).val g)) :
    Continuous[_, schwartzTopology d] T := by
  let _ := schwartzTopology d
  have h : EvaluationForms (R := R) (fun x => (T x).val) := fun g =>
    ⟨⟨(LinearMap.proj g).comp ((schwartzSubmodule d).subtype.comp T), hc g⟩, fun _ => rfl⟩
  have hs x := (mem_schwartzSubmodule_iff.mp (T x).property).1
  apply (schwartzWithSeminorms d).continuous_of_continuous_comp T
  rintro ⟨l, r, s⟩
  let p := (schwartzSeminormFamily d (l, r, s)).comp T
  apply p.continuous_of_lowerSemicontinuous
  have he (x : X) : ENNReal.ofReal (p x) = schwartzDerivativeSeminorm d l r s (T x).val :=
    ENNReal.ofReal_toReal ((mem_schwartzSubmodule_iff.mp (T x).property).2 l r s s.property).ne
  have hl : LowerSemicontinuous (fun x => ENNReal.ofReal (p x)) := by
    simp_rw [he]
    unfold schwartzDerivativeSeminorm HarishChandraSchwartz.nu
    apply lowerSemicontinuous_iSup
    intro g
    obtain ⟨L, hL⟩ := h.mixed hs l r g
    have hc' : Continuous (fun x => R.mixedInvariantDerivative l r (T x).val g) :=
      L.continuous.congr hL
    exact ((ENNReal.continuous_mul_const ENNReal.ofReal_ne_top).comp hc'.enorm).lowerSemicontinuous
  intro x a ha
  by_cases hp : 0 ≤ a
  · exact (hl x (ENNReal.ofReal a) ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hp).mpr ha)).mono
      fun _ hi => (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hp).mp hi
  · exact Eventually.of_forall fun y => lt_of_lt_of_le (lt_of_not_ge hp) (apply_nonneg p y)

end Barrelled

private theorem continuous_of_complete {X : Type*} [AddCommGroup X] [Module ℂ X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [FirstCountableTopology X] [CompleteSpace X]
    (T : X →ₗ[ℂ] schwartzSubmodule d) (hc : ∀ g, Continuous (fun x => (T x).val g)) :
    Continuous[_, schwartzTopology d] T := by
  have : (𝓤 X).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero_swapped]
    infer_instance
  exact continuous_schwartz_of_eval T hc

namespace Space
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {J : Type*} [TopologicalSpace J] [ChartedSpace H J] [Group J] [LieGroup I ∞ J]
  [WeaklyLocallyCompactSpace J] [SigmaCompactSpace J]
  {B : Type*} [TopologicalSpace B] {p : J → B} (V : Space I J p)

/-- Reduce continuity of a test-to-Schwartz map to pointwise continuity on tests. -/
theorem continuous_schwartz (hK : ∀ K, @CompleteSpace (V.stage K) (V.stageUniform K))
    (T : V.tests →ₗ[ℂ] schwartzSubmodule d)
    (hc : ∀ g, Continuous[V.topology, _] fun f => (T f).val g) :
    Continuous[V.topology, schwartzTopology d] T := by
  let _ := schwartzTopology d
  have := (schwartzWithSeminorms d).isTopologicalAddGroup
  have := (schwartzWithSeminorms d).continuousSMul
  have := (schwartzWithSeminorms d).toLocallyConvexSpace
  apply (V.continuous_iff T).mpr
  intro K
  let _ : AddCommGroup V.tests := V.tests.addCommGroup
  let _ : AddCommGroup (V.stage K) := (V.stage K).addCommGroup
  let T' : V.stage K →ₗ[ℂ] schwartzSubmodule d := T.comp (V.stage K).subtype
  let _ := V.stageUniform K
  let _ := V.stageTopology K
  let _ := V.stage_add K
  let _ : ContinuousSMul ℂ (V.stage K) := continuousSMul_induced (V.derivatives.comp (V.stage K).subtype)
  let _ := V.stage_firstCountable K
  let _ := hK K
  refine continuous_of_complete T' ?_
  intro g
  let _ := V.topology
  exact (hc g).comp (V.inclusion_continuous K)

end Space

section Ordinary
variable (R) (hI : R.IsInnerType)
local notation "S" => R.zeroReductive hI
local notation "I" => 𝓘(ℝ, RealReductiveGroup.lieAlgebra (R.zeroReductive hI))
local instance : ChartedSpace (S).lieAlgebra R.zeroGroup := (S).expChartedSpace
local instance : LieGroup I ∞ R.zeroGroup := (S).lieGroup ∞

open private smooth_and_compact_mixedInvariantDerivative nu_lt_top_of_compactSupport
  from Langlands.Representation.RealReductive.SliceSchwartzTest

/-- The ordinary compactly supported smooth tests on the group `⁰G` with
the exponential manifold structure. -/
abbrev zeroTests := source I R.zeroGroup

/-- Inclusion of ordinary test functions on `⁰G` in Harish-Chandra's Schwartz space. -/
def zeroInclusion (d : R.IwasawaCoordinates) :
    (zeroTests R hI).tests →ₗ[ℂ] schwartzSubmodule d :=
  (zeroTests R hI).tests.subtype.codRestrict _ fun f => by
    refine ⟨R.isSmoothOnZeroGroup_of_contMDiff hI f.property.1, ?_⟩
    intro l r s hs
    obtain ⟨hf, hk⟩ := smooth_and_compact_mixedInvariantDerivative R hI f.property.1
      f.property.2 l r
    exact nu_lt_top_of_compactSupport hf.continuous hk d hs

theorem continuous_zeroInclusion (d : R.IwasawaCoordinates) :
    Continuous[(zeroTests R hI).topology, schwartzTopology d] (zeroInclusion R hI d) := by
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  have : T2Space G := R.t2Space
  exact (zeroTests R hI).continuous_schwartz (source_complete (S).lieAlgebra R.zeroGroup)
    (zeroInclusion R hI d) (zeroTests R hI).continuous_value

end Ordinary
end Langlands.Endoscopy.GeometricTransfer.ArchTest
