import Langlands.Stabilization.Local.WeightedReal.PaleyWienerLift

/-! # Elliptic estimates and the inductive limit topology -/

noncomputable section

open Langlands.Analysis Langlands.Endoscopy.Archimedean.PW
open TopologicalSpace Set Function
open scoped Manifold ContDiff Topology Distributions

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

section Estimates

variable {E : Type*} {P : Data E} {r : Radius}
  {U : Type*} [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  {F : U →ₗ[ℂ] P.Family}

/-- Apply IV.1.3 at one higher degree to include degree zero as well. -/
theorem EllipticEstimates.full_bound (h : EllipticEstimates P r F)
    (haxis : ImaginaryAxisBoundStatement) (N : ℕ) :
    ∃ q : Seminorm ℂ U, Continuous q ∧
      ∀ f e w, weight r (P.size e) N w * ‖F f e w‖ ≤ q f := by
  obtain ⟨q, hq, hbound⟩ := h.2.2 (N+1) (Nat.succ_pos N)
  refine ⟨q, hq, fun f e w => ?_⟩
  refine le_trans ?_ (haxis (P.dim e) r r.property (P.size e) (N+1)
    (F f e) (h.1 f e) (h.2.1 f e (N+1) (Nat.succ_pos N)) (q f) (hbound f e) w)
  unfold weight
  have hbase : 1 ≤ 1 + (P.size e : ℝ) + ‖w‖ :=
    (le_add_of_nonneg_right (P.size e).property).trans (le_add_of_nonneg_right (norm_nonneg _))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase (Nat.le_succ N))
      (Real.exp_pos _).le) (norm_nonneg _)

theorem EllipticEstimates.mem_stage (h : EllipticEstimates P r F)
    (haxis : ImaginaryAxisBoundStatement) (f : U) : F f ∈ P.stage r := by
  refine ⟨h.1 f, fun N => ?_⟩
  obtain ⟨q, _, hq⟩ := h.full_bound haxis N
  exact ⟨q f, apply_nonneg q f, hq f⟩

/-- Continuity into the space with the full fixed-radius seminorms. -/
theorem EllipticEstimates.lift_stage [IsTopologicalAddGroup U]
    (h : EllipticEstimates P r F) (haxis : ImaginaryAxisBoundStatement) :
    ∃ T : U →ₗ[ℂ] P.Stage r, Continuous T ∧ (P.readStage r).comp T = F := by
  let T : U →ₗ[ℂ] P.Stage r := F.codRestrict (P.stage r) (h.mem_stage haxis)
  refine ⟨T, ?_, rfl⟩
  apply WithSeminorms.continuous_of_continuous_comp (P.withSeminorms r) T
  intro N
  obtain ⟨q, hq, hbound⟩ := h.full_bound haxis N
  apply Seminorm.continuous_of_le hq
  intro f
  exact P.seminorm_le r univ N (T f) (apply_nonneg q f) fun x _ => hbound f x.1 x.2

end Estimates

/-- It suffices to test continuity on subspaces of tests with fixed compact
support, with their induced topologies. -/
theorem continuous_of_continuous_testsOn
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace V X]
    [IsManifold 𝓘(ℝ, V) ∞ X] {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Module ℂ Y]
    [IsScalarTower ℝ ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]
    (L : ManifoldTestFunction 𝓘(ℝ, V) X →ₗ[ℂ] Y) :
    letI := testTopology V X
    (∀ K : Set X, IsCompact K → Continuous (L.comp (testsOn V K).subtype)) →
    Continuous L := by
  let := testTopology V X
  intro h
  rw [continuous_iff_le_induced]
  refine sInf_le ⟨?_, isTopologicalAddGroup_induced L, continuousSMul_induced (L.restrictScalars ℝ),
    LocallyConvexSpace.induced (L.restrictScalars ℝ)⟩
  intro p
  rw [continuous_induced_rng]
  let Ω := ManifoldTestFunction.openChartTarget 𝓘(ℝ, V) p
  let i := ManifoldTestFunction.ofOpenChartTest 𝓘(ℝ, V) p
  have hi : Continuous i := continuous_sInf_rng.mpr fun _ ht => ht.1 p
  change Continuous (L.comp i)
  apply (TestFunction.continuous_iff_continuous_comp _).mpr
  intro K hK
  let e := extChartAt 𝓘(ℝ, V) p
  let S := e.symm '' (K : Set V)
  have hS : IsCompact S := K.isCompact.image_of_continuousOn
    ((continuousOn_extChartAt_symm p).mono hK)
  have hs (g : 𝓓_{K}(V, ℂ)) : i (TestFunction.ofSupportedIn hK g) ∈ testsOn V S := by
    intro x hx
    simp only [i, ManifoldTestFunction.ofOpenChartTest_apply]
    by_cases hsrc : x ∈ (extChartAt 𝓘(ℝ, V) p).source
    · rw [indicator_of_mem hsrc, comp_apply]
      exact g.zero_on_compl (show e x ∉ K from fun hy => hx ⟨e x, hy, e.left_inv hsrc⟩)
    · rw [indicator_of_notMem hsrc]
  let j : 𝓓_{K}(V, ℂ) → testsOn V S := fun g => ⟨_, hs g⟩
  have hj : Continuous j := (hi.comp (TestFunction.continuous_ofSupportedIn hK)).subtype_mk hs
  exact (h S hS).comp hj

theorem paleyWienerLift : PaleyWienerLiftStatement := by
  intro haxis E P V _ _ _ X _ _ _ _ F
  let := testTopology V X
  have : ContinuousSMul ℝ P.Space := IsScalarTower.continuousSMul ℂ
  have : IsTopologicalAddGroup (ManifoldTestFunction 𝓘(ℝ, V) X) :=
    isTopologicalAddGroup_sInf fun _ ⟨_, ht, _, _⟩ => ht
  intro h
  have hmem (f : ManifoldTestFunction 𝓘(ℝ, V) X) : F f ∈ P.space := by
    let K := tsupport f.val
    have hf : f ∈ testsOn V K := fun _ hx => image_eq_zero_of_notMem_tsupport hx
    obtain ⟨r, hr⟩ := h K f.property.2
    exact ⟨r, hr.mem_stage haxis ⟨f, hf⟩⟩
  let L : ManifoldTestFunction 𝓘(ℝ, V) X →ₗ[ℂ] P.Space := F.codRestrict P.space hmem
  have hfac (K : Set X) (r : Radius)
      (hr : EllipticEstimates P r (U := ↥(testsOn V K)) (F.comp (testsOn V K).subtype)) :
      ∃ T : testsOn V K →ₗ[ℂ] P.Stage r, Continuous T ∧
        (P.incl r).comp T = L.comp (testsOn V K).subtype := by
    obtain ⟨T, hT, he⟩ := hr.lift_stage haxis
    refine ⟨T, hT, LinearMap.ext fun f => ?_⟩
    apply Subtype.ext
    exact LinearMap.congr_fun he f
  refine ⟨L, ⟨?_, rfl, fun K r _ => hfac K r⟩, ?_⟩
  · apply continuous_of_continuous_testsOn V L
    intro K hK
    obtain ⟨r, hr⟩ := h K hK
    obtain ⟨T, hT, he⟩ := hfac K r hr
    rw [← he]
    exact (P.continuous_incl r).comp hT
  · rintro M ⟨_, he, _⟩
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    exact LinearMap.congr_fun he f

end Langlands.Stabilization.Local.WeightedReal
