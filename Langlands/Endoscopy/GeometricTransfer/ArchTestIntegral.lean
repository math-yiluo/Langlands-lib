import Langlands.Endoscopy.GeometricTransfer.ArchStageComplete
import Langlands.Endoscopy.GeometricTransfer.ArchIntegralContinuity

/-! # Continuity of integral operators between archimedean test spaces -/

noncomputable section
open MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology Uniformity
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer.ArchTest.Space
open Langlands.Analysis SimultaneousTransfer

universe u v
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace V G] [LieGroup 𝓘(ℝ, V) ∞ G]
  [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G]
  {M : Type v} [Group M] [TopologicalSpace M] [ChartedSpace W M] [LieGroup 𝓘(ℝ, W) ∞ M]
  [WeaklyLocallyCompactSpace M] [SigmaCompactSpace M]
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : G → X} {q : M → Y}
  (A : Space 𝓘(ℝ, V) G p) (B : Space 𝓘(ℝ, W) M q)
  (ha : ∀ K, @CompleteSpace (A.stage K) (A.stageUniform K))
  (hb : ∀ K, @CompleteSpace (B.stage K) (B.stageUniform K))

include ha hb in
/-- Pointwise continuous coordinates on each source stage suffice for continuity to the
whole target, provided the target support bounds admit a countable exhaustion. -/
theorem continuous_of_stage_values (C : CompactExhaustion Y) (L : A.tests →ₗ[ℂ] B.tests)
    (hv : ∀ K y, Continuous[A.stageTopology K, _] (fun f : A.stage K => (L f.val).val y)) :
    Continuous[A.topology, B.topology] L := by
  let _ := B.topology
  let _ := B.addGroup
  let _ := B.smul
  let _ := B.locallyConvex
  let R : FrechetStages.{v,v} B.tests :=
    (B.testStages measureFrame (fun _ : Unit => 0) C hb (fun _ => continuous_const)).toFrechetStages
  apply (A.continuous_iff L).mpr
  intro K
  let _ := A.stageUniform K
  let _ := A.stageTopology K
  let _ := A.stage_add K
  let _ := A.stage_smul K
  let _ := A.stage_firstCountable K
  let _ := A.stage_hausdorff K
  let _ := A.stage_convex K
  let _ := ha K
  let U : A.stage K →ₗ[ℂ] B.tests := L.comp (A.stage K).subtype
  have hc : Continuous U := by
    refine (R.continuous_of_coordinates (X := A.stage K) (T := U) (fun y f => f.val y)
      (fun _ _ h => Subtype.ext (funext h)) ?_ ?_).1
    · exact hv K
    · exact fun n y => (B.continuous_value y).comp (R.map n).continuous
  exact hc

variable {Z : Type*} [MeasurableSpace Z]

include ha hb in
/-- Any test-to-test linear operator with these absolutely convergent weighted point
integrals is continuous for the locally convex inductive limit topologies. -/
theorem continuous_integral (C : CompactExhaustion Y) (L : A.tests →ₗ[ℂ] B.tests)
    (μ : Measure Z) (r : M → ℂ) (w : M → Z → ℂ) (a : M → Z → G)
    (hi : ∀ (y : M) (f : A.tests), Integrable (fun z => w y z * f.val (a y z)) μ)
    (he : ∀ (y : M) (f : A.tests), (L f).val y = r y * ∫ z, w y z * f.val (a y z) ∂μ) :
    Continuous[A.topology, B.topology] L := by
  apply A.continuous_of_stage_values B ha hb C L
  intro K y
  let _ := A.stageUniform K
  let _ := A.stageTopology K
  let _ := A.stage_add K
  let _ := A.stage_smul K
  let _ := A.stage_firstCountable K
  let _ := ha K
  have : (𝓤 (A.stage K)).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero_swapped]
    infer_instance
  let _ : BaireSpace (A.stage K) := by infer_instance
  let _ : BarrelledSpace ℝ (A.stage K) := BaireSpace.instBarrelledSpace
  let R : A.stage K →ₗ[ℂ] (Z → ℂ) := {
    toFun := fun f z => w y z * f.val.val (a y z)
    map_add' := fun _ _ => funext fun _ => mul_add _ _ _
    map_smul' := fun _ _ => funext fun _ => mul_left_comm _ _ _ }
  have hR (z : Z) : Continuous fun f => R f z := by
    let _ := A.topology
    exact continuous_const.mul ((A.continuous_value (a y z)).comp (A.inclusion_continuous K))
  simp_rw [he]
  have h := ArchIntegrals.continuous_integrateForms (X := A.stage K) μ R
    (fun f => hi y f.val) hR
  exact continuous_const.mul h

/-- Construct the continuous operator from absolute convergence and membership of each
output function in the target test space. -/
def integralOperator (ha : ∀ K, @CompleteSpace (A.stage K) (A.stageUniform K))
    (hb : ∀ K, @CompleteSpace (B.stage K) (B.stageUniform K))
    (C : CompactExhaustion Y) (μ : Measure Z) (r : M → ℂ) (w : M → Z → ℂ) (a : M → Z → G)
    (hi : ∀ (y : M) (f : A.tests), Integrable (fun z => w y z * f.val (a y z)) μ)
    (hm : ∀ f : A.tests, (fun y => r y * ∫ z, w y z * f.val (a y z) ∂μ) ∈ B.tests) :
    letI := A.topology
    letI := B.topology
    A.tests →L[ℂ] B.tests := by
  letI := A.topology
  letI := B.topology
  let R (y : M) : A.tests →ₗ[ℂ] (Z → ℂ) := {
    toFun := fun f z => w y z * f.val (a y z)
    map_add' := fun _ _ => funext fun _ => mul_add _ _ _
    map_smul' := fun _ _ => funext fun _ => mul_left_comm _ _ _ }
  let L := (LinearMap.pi fun y => r y • integrateForms μ (R y) (hi y)).codRestrict B.tests hm
  exact ⟨L, A.continuous_integral B ha hb C L μ r w a hi (fun _ _ => rfl)⟩

end Langlands.Endoscopy.GeometricTransfer.ArchTest.Space
