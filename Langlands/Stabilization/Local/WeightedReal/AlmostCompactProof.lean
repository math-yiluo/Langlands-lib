import Langlands.Stabilization.Local.WeightedReal.AlmostCompact
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # The cutoff map onto the closed space of compatible families -/

noncomputable section

open Langlands.Analysis TopologicalSpace Set Function
open scoped Manifold ContDiff Topology Distributions

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- A point evaluation is continuous for the chart test topology. -/
theorem continuous_test_eval (p : X) :
    letI := testTopology E X
    Continuous (fun f : ManifoldTestFunction 𝓘(ℝ, E) X => f.val p) := by
  let ev : ManifoldTestFunction 𝓘(ℝ, E) X →ₗ[ℝ] ℂ :=
    { toFun := fun f => f.val p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let := testTopology E X
  change Continuous ev
  rw [continuous_iff_le_induced]
  refine sInf_le ⟨?_, isTopologicalAddGroup_induced ev, continuousSMul_induced ev,
    LocallyConvexSpace.induced ev⟩
  intro x
  rw [continuous_induced_rng]
  change Continuous (fun g : 𝓓(ManifoldTestFunction.openChartTarget 𝓘(ℝ, E) x, ℂ) =>
    (ManifoldTestFunction.ofOpenChartTest 𝓘(ℝ, E) x g).val p)
  simp only [ManifoldTestFunction.ofOpenChartTest_apply]
  by_cases hp : p ∈ (extChartAt 𝓘(ℝ, E) x).source
  · simp only [indicator_of_mem hp, comp_apply]
    exact continuous_eval_const _
  · simp only [indicator_of_notMem hp]
    exact continuous_const

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {A : Type*} [TopologicalSpace A] [T2Space A] [SecondCountableTopology A]
  [ChartedSpace V A] [IsManifold 𝓘(ℝ, V) ∞ A]

/-- A smooth compact cutoff of value one at any specified height. -/
theorem exists_height_cutoff (a : A) :
    ∃ b : ManifoldTestFunction 𝓘(ℝ, V) A, b.val a = 1 := by
  have : LocallyCompactSpace A := ChartedSpace.locallyCompactSpace V A
  obtain ⟨K, hK, hKa⟩ := exists_compact_mem_nhds a
  obtain ⟨b, hb, -, hs, h1⟩ := exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, V)
    (n := ⊤) isOpen_interior isClosed_singleton (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hKa))
  have hbc : HasCompactSupport b := hK.of_isClosed_subset isClosed_closure
    (closure_minimal (hs ▸ interior_subset) hK.isClosed)
  refine ⟨⟨fun y => (b y : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp hb, ?_⟩, ?_⟩
  · apply hbc.mono
    intro y hy h
    exact hy (by simp [show b y = 0 from h])
  · change (b a : ℂ) = 1
    rw [(h1 a).mp rfl, Complex.ofReal_one]

variable (H : X → A)

omit [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A function is recovered from its cutoff family: cut off by a test equal to one at
`H x` and evaluate at `x`. -/
theorem cutoffFamily_injective : Injective (cutoffFamily E V H) := by
  intro f g h
  apply Subtype.ext
  funext x
  obtain ⟨b, hb⟩ := exists_height_cutoff V (H x)
  have he := congrFun (congrArg Subtype.val (congrFun h b)) x
  change b.val (H x) * f.val x = b.val (H x) * g.val x at he
  simpa only [hb, one_mul] using he

omit [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The image of the cutoff map is exactly the set of compatible families. -/
theorem range_cutoffFamily :
    Set.range (cutoffFamily E V H) = {φ | CompatibleCutoffs E V H φ} := by
  ext φ
  constructor
  · rintro ⟨f, rfl⟩ b c x
    exact mul_left_comm (c.val (H x)) (b.val (H x)) (f.val x)
  · intro h
    choose b hb using fun x => exists_height_cutoff V (H x)
    let f := fun x => (φ (b x)).val x
    have he (c : ManifoldTestFunction 𝓘(ℝ, V) A) : (fun x => c.val (H x) * f x) = (φ c).val := by
      funext x
      exact (h (b x) c x).trans (by rw [hb x, one_mul])
    have hf : f ∈ almostCompact E V H := by
      intro c
      rw [he c]
      exact (φ c).property
    exact ⟨⟨f, hf⟩, funext fun c => Subtype.ext (he c)⟩

omit [FiniteDimensional ℝ V] [T2Space A] [SecondCountableTopology A] [IsManifold 𝓘(ℝ, V) ∞ A] in
/-- The compatible families form a closed subset of the product of test spaces. -/
theorem isClosed_compatibleCutoffs :
    letI := testTopology E X
    IsClosed {φ | CompatibleCutoffs E V H φ} := by
  let := testTopology E X
  simp only [CompatibleCutoffs, ofPred_forall]
  refine isClosed_iInter fun b => isClosed_iInter fun c => isClosed_iInter fun x => ?_
  exact isClosed_eq (continuous_const.mul ((continuous_test_eval E x).comp (continuous_apply b)))
    (continuous_const.mul ((continuous_test_eval E x).comp (continuous_apply c)))

omit [FiniteDimensional ℝ V] [T2Space A] [SecondCountableTopology A] [IsManifold 𝓘(ℝ, V) ∞ A] in
/-- Neighborhoods of zero for the induced topology are controlled by finitely many cutoffs. -/
theorem mem_nhds_zero_almostCompact :
    letI := testTopology E X
    letI := almostCompactTopology E V H
    ∀ U : Set (almostCompact E V H), U ∈ 𝓝 0 ↔
      ∃ (s : Finset (ManifoldTestFunction 𝓘(ℝ, V) A))
        (W : ManifoldTestFunction 𝓘(ℝ, V) A → Set (ManifoldTestFunction 𝓘(ℝ, E) X)),
        (∀ b, W b ∈ 𝓝 0) ∧ {f | ∀ b ∈ s, cutoffFamily E V H f b ∈ W b} ⊆ U := by
  let := testTopology E X
  let := almostCompactTopology E V H
  intro U
  have hi : Topology.IsInducing (cutoffFamily E V H) := ⟨rfl⟩
  rw [hi.nhds_eq_comap, map_zero, nhds_pi, Filter.mem_comap]
  constructor
  · rintro ⟨B, hB, hU⟩
    obtain ⟨s, W, hW, hsub⟩ := Filter.mem_pi'.mp hB
    exact ⟨s, W, hW, fun _ hf => hU (hsub hf)⟩
  · rintro ⟨s, W, hW, hU⟩
    exact ⟨Set.pi (↑s) W, Filter.pi_mem_pi s.finite_toSet (fun b _ => hW b), hU⟩

/-- The product presentation of MW V.1.2. -/
theorem almostCompactPresentation
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type*) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : Type*) [TopologicalSpace A] [T2Space A] [SecondCountableTopology A]
    [ChartedSpace V A] [IsManifold 𝓘(ℝ, V) ∞ A] (H : X → A) :
    AlmostCompactPresentationStatement E X V A H := by
  let := testTopology E X
  let := almostCompactTopology E V H
  refine ⟨⟨⟨⟨rfl⟩, cutoffFamily_injective E V H⟩, ?_⟩, range_cutoffFamily E V H,
    mem_nhds_zero_almostCompact E V H⟩
  rw [range_cutoffFamily]
  exact isClosed_compatibleCutoffs E V H

end Langlands.Stabilization.Local.WeightedReal
