import Langlands.Representation.Archimedean.ManifoldTestEnvelopingAction
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Topology.ContinuousMap.Algebra

/-! # Archimedean tests and the topology of compact support modulo a central torus -/

noncomputable section
open Langlands.Archimedean Langlands.Analysis Langlands.Geometry.Manifold TopologicalSpace
open scoped Topology Manifold ContDiff
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer.ArchTest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G]
  {B : Type*} [TopologicalSpace B]

/-- In group coordinates a twist is a left torsor with a chosen base point.
For an auxiliary extension `p` is the projection to the downstairs torsor. -/
structure Space (p : G → B) where
  tests : Submodule ℂ (G → ℂ)
  smooth : ∀ f : tests, ContMDiff I 𝓘(ℝ, ℂ) ∞ (f : G → ℂ)
  bounded : ∀ f : tests, ∃ K : Compacts B, tsupport (f : G → ℂ) ⊆ p ⁻¹' (K : Set B)

/-- Ordinary smooth compactly supported tests in group coordinates. -/
def source : Space I G (id : G → G) where
  tests := manifoldTestFunctions I G
  smooth f := f.property.1
  bounded f := ⟨⟨_, f.property.2⟩, Set.Subset.rfl⟩

variable {G} [Group G]

/-- Auxiliary tests with inverse central character and compact support downstairs. -/
def auxiliary {C : Type*} [Group C] (p : G → B) (i : C →* G) (χ : C →* ℂˣ) :
    Space I G p where
  tests := {
    carrier := {f | ContMDiff I 𝓘(ℝ, ℂ) ∞ f ∧
      (∃ K : Compacts B, tsupport f ⊆ p ⁻¹' (K : Set B)) ∧
      ∀ c x, f (i c * x) = (χ c : ℂ)⁻¹ * f x}
    zero_mem' := ⟨contMDiff_const, ⟨⊥, by simp⟩, by simp⟩
    add_mem' := by
      rintro f g ⟨hf, ⟨K, hK⟩, ef⟩ ⟨hg, ⟨L, hL⟩, eg⟩
      exact ⟨hf.add hg, ⟨K ⊔ L, (tsupport_add f g).trans (Set.union_subset_union hK hL)⟩,
        fun c x => by simp only [Pi.add_apply, ef, eg, mul_add]⟩
    smul_mem' := by
      rintro a f ⟨hf, ⟨K, hK⟩, ef⟩
      exact ⟨((a • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contDiff.contMDiff.comp hf,
        ⟨K, (tsupport_smul_subset_right (fun _ => a) f).trans hK⟩,
        fun c x => by simp only [Pi.smul_apply, ef, smul_eq_mul, mul_left_comm a]⟩ }
  smooth f := f.property.1
  bounded f := f.property.2.1

variable [LieGroup I ∞ G]
local notation "𝔤" => GroupLieAlgebra I G

/-- All smooth functions, with no support restriction along the auxiliary fibers. -/
def smoothFunctions : Submodule ℂ (G → ℂ) where
  carrier := {f | ContMDiff I 𝓘(ℝ, ℂ) ∞ f}
  zero_mem' := contMDiff_const
  add_mem' hf hg := ContMDiff.add hf hg
  smul_mem' a _ hf := ((a • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contDiff.contMDiff.comp hf

/-- Differentiate left translations along one real Lie algebra direction. -/
def direction (X : 𝔤) : Module.End ℂ (smoothFunctions (G := G) I) where
  toFun f := ⟨leftRegularDirectionalValue I X f, contMDiff_leftRegularDirectionalValue I X f.property⟩
  map_add' f g := Subtype.ext (funext fun x =>
    groupDirectionalValue_add I X ((show ContMDiff I 𝓘(ℝ, ℂ) ∞ (f : G → ℂ) from f.property).comp
      (contMDiff_inv I ∞)) ((show ContMDiff I 𝓘(ℝ, ℂ) ∞ (g : G → ℂ) from g.property).comp
      (contMDiff_inv I ∞)) x⁻¹)
  map_smul' a f := Subtype.ext (funext fun x => groupDirectionalValue_const_smul I X a
    ((show ContMDiff I 𝓘(ℝ, ℂ) ∞ (f : G → ℂ) from f.property).comp (contMDiff_inv I ∞)) x⁻¹)

/-- Products of Lie derivatives, including the identity for the empty word. -/
def word : List 𝔤 → Module.End ℂ (smoothFunctions (G := G) I)
  | [] => LinearMap.id
  | X :: w => (direction I X).comp (word w)

theorem word_support (w : List 𝔤) (f : smoothFunctions (G := G) I) :
    tsupport (word I w f : G → ℂ) ⊆ tsupport (f : G → ℂ) := by
  induction w with
  | nil => exact Set.Subset.rfl
  | cons X w ih => exact (tsupport_leftRegularDirectionalValue_subset I X (word I w f)).trans ih

namespace Space
variable {I} {p : G → B} (V : Space I G p)

/-- Fixed compact support downstairs. -/
def stage (K : Compacts B) : Submodule ℂ V.tests where
  carrier := {f | tsupport (f : G → ℂ) ⊆ p ⁻¹' (K : Set B)}
  zero_mem' := by simp
  add_mem' {f g} hf hg := (tsupport_add f.val g.val).trans (Set.union_subset hf hg)
  smul_mem' a f hf := (tsupport_smul_subset_right (fun _ => a) f.val).trans hf

def smoothMap : V.tests →ₗ[ℂ] smoothFunctions (G := G) I :=
  V.tests.subtype.codRestrict _ V.smooth

/-- All derivatives on all compact sets upstairs. The spaces `C(L, ℂ)` carry the sup norm. -/
def derivatives : V.tests →ₗ[ℂ] (List 𝔤 → ∀ L : Compacts G, C(L, ℂ)) where
  toFun f w L := ⟨fun x => (word I w (V.smoothMap f)).val x,
    (show ContMDiff I 𝓘(ℝ, ℂ) ∞ (word I w (V.smoothMap f) : G → ℂ) from
      (word I w (V.smoothMap f)).property).continuous.comp continuous_subtype_val⟩
  map_add' f g := by
    funext w L
    apply ContinuousMap.ext
    intro x
    simp only [map_add]
    rfl
  map_smul' a f := by
    funext w L
    apply ContinuousMap.ext
    intro x
    simp only [map_smul]
    rfl

/-- The empty word recovers point values, even for tests only compact modulo the center. -/
theorem derivatives_injective : Function.Injective V.derivatives := by
  intro f g h
  apply Subtype.ext
  funext x
  let L : Compacts G := ⟨{x}, isCompact_singleton⟩
  exact congrArg (fun q : List 𝔤 → ∀ K : Compacts G, C(K, ℂ) =>
    q [] L ⟨x, Set.mem_singleton x⟩) h

/-- On each stage take uniform convergence of derivatives on compacts. -/
@[instance_reducible] def stageTopology (K : Compacts B) : TopologicalSpace (V.stage K) :=
  induced (V.derivatives.comp (V.stage K).subtype) inferInstance

/-- Final topology before passage to locally convex spaces. -/
@[instance_reducible] def finalTopology : TopologicalSpace V.tests :=
  ⨆ K : Compacts B, coinduced (V.stage K).subtype (V.stageTopology K)

/-- The locally convex inductive limit over compact sets downstairs. -/
@[instance_reducible] def topology : TopologicalSpace V.tests :=
  sInf {t : TopologicalSpace V.tests | V.finalTopology ≤ t ∧
    @IsTopologicalAddGroup _ t _ ∧ @ContinuousSMul ℂ V.tests _ _ t ∧
    @LocallyConvexSpace ℝ V.tests _ _ _ _ t}

theorem addGroup : @IsTopologicalAddGroup _ V.topology _ :=
  isTopologicalAddGroup_sInf fun _ ⟨_, h, _, _⟩ => h

theorem smul : @ContinuousSMul ℂ V.tests _ _ V.topology :=
  continuousSMul_sInf fun _ ⟨_, _, h, _⟩ => h

theorem locallyConvex : @LocallyConvexSpace ℝ V.tests _ _ _ _ V.topology :=
  .sInf fun _ ⟨_, _, _, h⟩ => h

theorem finalTopology_le : V.finalTopology ≤ V.topology :=
  le_sInf fun _ h => h.1

theorem inclusion_continuous (K : Compacts B) :
    Continuous[V.stageTopology K, V.topology] (V.stage K).subtype := by
  rw [continuous_iff_coinduced_le]
  exact (le_iSup_of_le K le_rfl).trans V.finalTopology_le

/-- Continuity of a linear map can be checked separately for every support bound. -/
theorem continuous_iff {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W]
    [IsScalarTower ℝ ℂ W] [t : TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℂ W] [LocallyConvexSpace ℝ W] (T : V.tests →ₗ[ℂ] W) :
    Continuous[V.topology, t] T ↔
      ∀ K, Continuous[V.stageTopology K, t] (T ∘ (V.stage K).subtype) := by
  constructor
  · intro h K
    let _ := V.topology
    let _ := V.stageTopology K
    exact h.comp (V.inclusion_continuous K)
  · intro h
    rw [continuous_iff_le_induced]
    refine sInf_le ⟨?_, isTopologicalAddGroup_induced T, continuousSMul_induced T,
      LocallyConvexSpace.induced (T.restrictScalars ℝ)⟩
    rw [finalTopology, iSup_le_iff]
    intro K
    rw [← continuous_iff_le_induced, continuous_coinduced_dom]
    exact h K

theorem continuous_derivatives : Continuous[V.topology, _] V.derivatives := by
  rw [V.continuous_iff]
  exact fun _ => continuous_induced_dom

theorem hausdorff : @T2Space V.tests V.topology := by
  let _ := V.topology
  exact T2Space.of_injective_continuous V.derivatives_injective V.continuous_derivatives

theorem continuous_value (x : G) : Continuous[V.topology, _] (fun f : V.tests => f.val x) := by
  let L : Compacts G := ⟨{x}, isCompact_singleton⟩
  let y : L := ⟨x, Set.mem_singleton x⟩
  let _ := V.topology
  have h : Continuous fun f : V.tests => V.derivatives f [] L :=
    (continuous_apply L).comp ((continuous_apply []).comp V.continuous_derivatives)
  exact (continuous_eval_const y).comp h

end Space

/-- On source tests supported in `K`, the sup on `K` controls the derivative everywhere. -/
theorem source_norm_le (K : Compacts G) (f : (source I G).stage K) (w : List 𝔤) (x : G) :
    ‖(word I w ((source I G).smoothMap f.val)).val x‖ ≤
      ‖(source I G).derivatives f.val w K‖ := by
  by_cases hx : x ∈ K
  · exact ContinuousMap.norm_coe_le_norm ((source I G).derivatives f.val w K) ⟨x, hx⟩
  · have h := (word_support I w ((source I G).smoothMap f.val)).trans f.property
    rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (h hy)), norm_zero]
    exact norm_nonneg _

end Langlands.Endoscopy.GeometricTransfer.ArchTest
