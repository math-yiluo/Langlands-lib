import Langlands.Endoscopy.GeometricTransfer.ArchStageTopology
import Langlands.Endoscopy.GeometricTransfer.ArchLocalization

/-! # Right translation on the test space and support under pullback -/

noncomputable section
open Langlands.Archimedean TopologicalSpace Set
open scoped Topology Manifold ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
namespace ArchTest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {B : Type*} [TopologicalSpace B] {p : G → B}

theorem word_mulRight (z : G) {f g : smoothFunctions (G := G) I}
    (h : ∀ x, g.val x = f.val (x * z)) (w : List (GroupLieAlgebra I G)) (x : G) :
    (word I w g).val x = (word I w f).val (x * z) := by
  induction w generalizing x with
  | nil => exact h x
  | cons Y w ih =>
    change leftRegularDirectionalValue I Y (word I w g) x =
      leftRegularDirectionalValue I Y (word I w f) (x * z)
    have he : (fun y : G => (word I w g).val (y⁻¹ * x)) =
        fun y : G => (word I w f).val (y⁻¹ * (x * z)) := by
      funext y
      rw [ih, mul_assoc]
    rw [leftRegularDirectionalValue_eq, leftRegularDirectionalValue_eq, he]
    rfl

namespace Space
variable {I} (V : Space I G p) (P : Module.End ℂ V.tests) (z : G) (e : B ≃ₜ B)
  (hP : ∀ (f : V.tests) x, (P f).val x = f.val (x * z)) (hp : ∀ x, p (x * z) = e (p x))

include hP in
theorem tsupport_mulRight (f : V.tests) :
    tsupport (P f).val = (fun x => x * z) ⁻¹' tsupport f.val := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  rw [show (P f).val = f.val ∘ Homeomorph.mulRight z from funext (hP f)]
  exact tsupport_comp_eq_preimage _ _

/-- Translation of a compact support bound downstairs. -/
def pullCompact (K : Compacts B) : Compacts B :=
  ⟨e.symm '' (K : Set B), K.isCompact.image e.symm.continuous⟩

/-- Right pullback between the corresponding fixed support stages. -/
def pullStage (hP : ∀ (f : V.tests) x, (P f).val x = f.val (x * z))
    (hp : ∀ x, p (x * z) = e (p x)) (K : Compacts B) :
    V.stage K →ₗ[ℂ] V.stage (pullCompact e K) :=
  (P.comp (V.stage K).subtype).codRestrict _ fun f x hx => by
    change x ∈ tsupport (P f.val).val at hx
    rw [V.tsupport_mulRight P z hP] at hx
    exact ⟨p (x * z), f.property hx, by rw [hp, e.symm_apply_apply]⟩

theorem continuous_pullStage (K : Compacts B) :
    Continuous[V.stageTopology K, V.stageTopology (pullCompact e K)]
      (V.pullStage P z e hP hp K) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ := V.stageTopology K
  rw [V.stageTopology_eq (pullCompact e K), continuous_induced_rng]
  apply continuous_pi
  intro w
  let m : C(G, G) := ⟨fun x => x * z, continuous_id.mul continuous_const⟩
  refine ((ContinuousMap.continuous_precomp m).comp
    ((continuous_apply w).comp (V.continuous_coordinates K))).congr ?_
  intro f
  apply ContinuousMap.ext
  intro x
  exact (word_mulRight I z (f := V.smoothMap f.val) (g := V.smoothMap (P f.val))
    (hP f.val) w x).symm

include hP hp in
theorem continuous_mulRight : Continuous[V.topology, V.topology] P := by
  let _ := V.topology
  let _ := V.addGroup
  let _ := V.smul
  let _ := V.locallyConvex
  refine (V.continuous_iff P).mpr fun K => ?_
  let _ := V.stageTopology K
  let _ := V.stageTopology (pullCompact e K)
  exact (V.inclusion_continuous _).comp (V.continuous_pullStage P z e hP hp K)

end Space
end ArchTest

namespace ArchOrbital
variable {A : ArchOrbital} {m : A.X → A.X} {T : Module.End ℂ A.Q}

/-- A pullback of functions that descends to the orbital quotient. -/
structure TestPullback (A : ArchOrbital) (m : A.X → A.X) (T : Module.End ℂ A.Q) where
  continuous : Continuous m
  raw : A.tests.Test →L[ℂ] A.tests.Test
  value : ∀ f, A.value (raw f) = A.value f ∘ m
  descends : ∀ f, T (A.proj f) = A.proj (raw f)

namespace TestPullback
variable (P : A.TestPullback m T)

include P in
theorem continuous_map : Continuous T := by
  exact (A.continuous_iff T).mpr ((A.proj.continuous.comp P.raw.continuous).congr
    fun f => (P.descends f).symm)

def map : A.Q →L[ℂ] A.Q := ⟨T, P.continuous_map⟩

theorem supported {S R : Set A.X} (h : MapsTo m S R) {δ : A.Q →L[ℂ] ℂ}
    (hδ : δ ∈ A.supported S) : δ.comp P.map ∈ A.supported R := by
  intro f hf
  change δ (T (A.proj f)) = 0
  rw [P.descends]
  apply hδ
  change Disjoint (tsupport (A.value (P.raw f))) S
  rw [P.value]
  exact Set.disjoint_left.mpr fun _ hx hs => Set.disjoint_left.mp hf
    (tsupport_comp_subset_preimage _ P.continuous hx) (h hs)

theorem geometric {ι : Type*} {orbit : ι → Set A.X} (r : ι → ι)
    (h : ∀ i, MapsTo m (orbit i) (orbit (r i))) {δ : A.Q →L[ℂ] ℂ}
    (hδ : δ ∈ A.geometric orbit) : δ.comp P.map ∈ A.geometric orbit := by
  obtain ⟨s, hs, hδ⟩ := hδ
  refine ⟨r '' s, hs.image r, P.supported ?_ hδ⟩
  intro x hx
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨r i, mem_image_of_mem r hi, h i hx⟩

end TestPullback
end ArchOrbital
end Langlands.Endoscopy.GeometricTransfer
