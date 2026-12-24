import Langlands.Endoscopy.GeometricTransfer.ArchStageTopology
import Langlands.Endoscopy.GeometricTransfer.ArchContinuity
import Langlands.Endoscopy.GeometricTransfer.ArchCutoff

/-! # Countable stages for archimedean orbital quotients -/

noncomputable section
open Langlands.Analysis Langlands.Endoscopy.SimultaneousTransfer TopologicalSpace Set Filter
open scoped Topology Manifold ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer

universe u v

/-- The quotient inherits real local convexity by openness of the projection. -/
theorem ArchOrbital.locallyConvex_quotient (A : ArchOrbital)
    [Module ℝ A.tests.Test] [IsScalarTower ℝ ℂ A.tests.Test]
    [LocallyConvexSpace ℝ A.tests.Test] : LocallyConvexSpace ℝ A.Q := by
  rw [locallyConvexSpace_iff_exists_convex_subset_zero]
  intro S hS
  have hq := A.tests.kernel.isOpenQuotientMap_mkQ.map_nhds_eq (0 : A.tests.Test)
  rw [map_zero] at hq
  have hs : A.tests.kernel.mkQ ⁻¹' S ∈ 𝓝 (0 : A.tests.Test) := mem_map.mp (hq ▸ hS)
  obtain ⟨U, hu, hc, hU⟩ :=
    (locallyConvexSpace_iff_exists_convex_subset_zero ℝ A.tests.Test).mp inferInstance _ hs
  refine ⟨A.tests.kernel.mkQ '' U, ?_, hc.linear_image (A.tests.kernel.mkQ.restrictScalars ℝ),
    image_subset_iff.mpr hU⟩
  rw [← hq]
  exact image_mem_map hu

namespace ArchTest.Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {B : Type*} [TopologicalSpace B] {p : G → B} {J : Type v}
  (V : ArchTest.Space I G p)

/-- Inclusion for an enlarged support bound. -/
def enlarge {K L : Compacts B} (h : (K : Set B) ⊆ L) : V.stage K →ₗ[ℂ] V.stage L :=
  Submodule.inclusion fun _ hf _ hx => h (hf hx)

theorem continuous_enlarge {K L : Compacts B} (h : (K : Set B) ⊆ L) :
    Continuous[V.stageTopology K, V.stageTopology L] (V.enlarge h) := by
  rw [V.stageTopology_eq L, continuous_induced_rng]
  exact V.continuous_coordinates K

/-- Use the compact sets of a chosen exhaustion as support bounds. -/
def bound (C : CompactExhaustion B) (n : ℕ) : Compacts B := ⟨C n, C.isCompact n⟩

variable (C : CompactExhaustion B)

theorem continuous_iff_exhaustion {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [Module ℝ Y]
    [IsScalarTower ℝ ℂ Y] [t : TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℂ Y] [LocallyConvexSpace ℝ Y] (T : V.tests →ₗ[ℂ] Y) :
    Continuous[V.topology, t] T ↔ ∀ n, Continuous[V.stageTopology (bound C n), t]
      (T ∘ (V.stage (bound C n)).subtype) := by
  rw [V.continuous_iff]
  refine ⟨fun h n => h (bound C n), ?_⟩
  intro h K
  obtain ⟨n, hn⟩ := C.exists_superset_of_isCompact K.isCompact
  let _ := V.stageTopology K
  let _ := V.stageTopology (bound C n)
  exact (h n).comp (V.continuous_enlarge (L := bound C n) hn)

variable [FiniteDimensional ℝ E] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G]
  (l : HaarFrame.{u}) (D : J → V.tests →ₗ[ℂ] ℂ)
  (hc : ∀ K, @CompleteSpace (V.stage K) (V.stageUniform K))
  (hd : ∀ i, Continuous[V.topology, _] (D i))

/-- The countable cover by fixed compact support stages. -/
def testStages (C : CompactExhaustion B)
    (hc : ∀ K, @CompleteSpace (V.stage K) (V.stageUniform K))
    (hd : ∀ i, Continuous[V.topology, _] (D i)) :
    ArchOrbital.TestStages.{u,v,u,u} (V.orbital l D) where
  E n := V.stage (bound C n)
  uniform n := V.stageUniform (bound C n)
  add n := V.stage_add (bound C n)
  smul n := V.stage_smul (bound C n)
  convex n := V.stage_convex (bound C n)
  first n := V.stage_firstCountable (bound C n)
  complete n := hc (bound C n)
  hausdorff n := V.stage_hausdorff (bound C n)
  map n := by
    let _ := V.stageTopology (bound C n)
    exact ⟨(V.stage (bound C n)).subtype, V.inclusion_continuous _⟩
  covers f := by
    obtain ⟨K, hK⟩ := V.bounded f
    obtain ⟨n, hn⟩ := C.exists_superset_of_isCompact K.isCompact
    exact ⟨n, ⟨f, fun x hx => hn (hK hx)⟩, rfl⟩
  orbital n i := by
    let _ := V.topology
    let _ := V.stageTopology (bound C n)
    exact (hd i).comp (V.inclusion_continuous (bound C n))

theorem finalTo {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [Module ℝ Y]
    [IsScalarTower ℝ ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℂ Y] [LocallyConvexSpace ℝ Y] :
    (V.testStages l D C hc hd).FinalTo Y := by
  intro T hT
  exact (V.continuous_iff_exhaustion C T).mpr hT

theorem finalTo_quotient (A : ArchOrbital)
    [Module ℝ A.tests.Test] [IsScalarTower ℝ ℂ A.tests.Test]
    [LocallyConvexSpace ℝ A.tests.Test] :
    (V.testStages l D C hc hd).FinalTo A.Q := by
  let _ := A.locallyConvex_quotient
  exact V.finalTo C l D hc hd

end ArchTest.Space
end Langlands.Endoscopy.GeometricTransfer
