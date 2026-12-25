import Langlands.Stabilization.Local.WeightedReal.RealStableRegular

/-! # Bounds modulo the center and support of the stable regular distributions -/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer Transfer.Archimedean GeometricTransfer ArchIntegrals
open scoped CategoryTheory.MonObj Manifold ContDiff Topology SimultaneousTransfer.PointInstances
  Transfer.Archimedean RealStable

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable (Y : RealStable)

local notation "A" => aux Y.S Y.W
local notation "J" => rationalPoints Y.J

private theorem aux_translate (g : (A).tests) (u : J) :
    (fun x => g.val (x * u)) ∈ (A).tests := by
  apply (aux_eq Y.S Y.W).ge
  obtain ⟨hg, hc, K, hK, hs⟩ := (toAux Y.S Y.W g).property
  refine ⟨hg.comp (contMDiff_id.mul contMDiff_const), ?_,
    (fun y => y * (Y.E.project u)⁻¹) '' K, hK.image (continuous_id.mul continuous_const), ?_⟩
  · intro c x
    dsimp only
    rw [mul_assoc]
    exact hc c (x * u)
  · intro y hy
    exact ⟨_, hs (y * u) hy, by simp⟩

private theorem aux_cover (g : (A).tests) (z : J) (hz : g.val z ≠ 0)
    (K : Compacts Y.points) :
    ∃ (t : Finset ((A).tests × Compacts J)) (L : Compacts J),
      ∀ (f : (A).stage K) (y : J), ‖f.val.val y‖ ≤
        (∑ j ∈ t, ‖j.1.val y‖) * ‖(A).derivatives f.val [] L‖ := by
  classical
  let _ : LocallyCompactSpace J := rationalPoint_locallyCompactSpace ℝ Y.J
  let U := fun j : (A).tests × Compacts J => Y.E.project ''
    (interior (j.2 : Set J) ∩ {x | 1 < ‖j.1.val x‖})
  have ho : ∀ j, IsOpen (U j) := fun j => project_open Y.E _
    (isOpen_interior.inter (isOpen_lt continuous_const ((A).smooth j.1).continuous.norm))
  have hU : (K : Set Y.points) ⊆ ⋃ j, U j := by
    intro b _
    obtain ⟨x, rfl⟩ := Y.E.project_surjective b
    obtain ⟨M, hM, hx⟩ := exists_compact_mem_nhds x
    let r : (A).tests := ⟨_, aux_translate Y g (x⁻¹ * z)⟩
    let s := (2 / g.val z) • r
    refine Set.mem_iUnion.mpr ⟨(s, ⟨M, hM⟩), x, ⟨mem_interior_iff_mem_nhds.mpr hx, ?_⟩, rfl⟩
    change 1 < ‖2 / g.val z * g.val (x * (x⁻¹ * z))‖
    rw [mul_inv_cancel_left, div_mul_cancel₀ _ hz]
    norm_num
  obtain ⟨t, ht⟩ := K.isCompact.elim_finite_subcover U ho hU
  let L : Compacts J := ⟨⋃ j ∈ t, (j.2 : Set J), t.isCompact_biUnion fun j _ => j.2.isCompact⟩
  refine ⟨t, L, fun f y => ?_⟩
  let B := ‖(A).derivatives f.val [] L‖
  by_cases hy : f.val.val y = 0
  · rw [hy, norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
  obtain ⟨j, hj, x, ⟨hx, hxj⟩, hxy⟩ := Set.mem_iUnion₂.mp (ht (f.property (subset_tsupport _ hy)))
  have hxL : x ∈ L := Set.mem_iUnion₂.mpr ⟨j, hj, interior_subset hx⟩
  have hfx : ‖f.val.val x‖ ≤ B :=
    ContinuousMap.norm_coe_le_norm ((A).derivatives f.val [] L) ⟨x, hxL⟩
  have hfg : ‖f.val.val x‖ ≤ ‖j.1.val x‖ * B :=
    hfx.trans (le_mul_of_one_le_left (norm_nonneg _) (le_of_lt hxj))
  have hc : y * x⁻¹ ∈ Y.E.project.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]
  rw [Y.E.project_ker] at hc
  obtain ⟨c, hc⟩ := hc
  have he : Y.E.includeCenter c * x = y := by rw [hc, inv_mul_cancel_right]
  refine le_trans (b := ‖j.1.val y‖ * B) ?_ (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun j : (A).tests × Compacts J => ‖j.1.val y‖)
      (fun _ _ => norm_nonneg _) hj) (norm_nonneg _))
  rw [← he, f.val.property.2.2 c x, j.1.property.2.2 c x, norm_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hfg (norm_nonneg _)

private theorem aux_stage (p : Regular Y.φ) (K : Compacts Y.points) :
    ∃ (L : Compacts J) (c : ℝ), 0 ≤ c ∧ ∀ f : (A).stage K,
      ‖individual Y.S Y.W Y.k p f.val‖ ≤ c * ‖(A).derivatives f.val [] L‖ := by
  by_cases h : ∃ (g : (A).tests) (z : J), g.val z ≠ 0
  case neg =>
    refine ⟨⊥, 0, le_rfl, fun f => ?_⟩
    have hf : f.val = 0 := Subtype.ext (funext fun y => Classical.byContradiction fun hy => h ⟨f.val, y, hy⟩)
    rw [hf, map_zero, norm_zero, zero_mul]
  obtain ⟨g, z, hz⟩ := h
  obtain ⟨t, L, ht⟩ := aux_cover Y g z hz K
  let w := weightedOrbit (rationalTwist Y.φ) p.val le_rfl 1
  let b := fun x => ∑ j ∈ t, ‖w j.1.val x‖
  let a := (Real.sqrt (absF (movingDet (adjointDifferential Y.θ (Y.E.project p.val)))) : ℂ)
  have hb : Integrable b (Y.S.orbit p).ν :=
    integrable_finsetSum t (f := fun j x => ‖w j.1.val x‖) (fun j _ => (Y.k p j.1).norm)
  refine ⟨L, ‖a‖ * (∫ x, b x ∂(Y.S.orbit p).ν), mul_nonneg (norm_nonneg _)
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _), fun f => ?_⟩
  let B := ‖(A).derivatives f.val [] L‖
  change ‖a * (∫ x, w f.val.val x ∂(Y.S.orbit p).ν)‖ ≤ _
  rw [norm_mul, mul_assoc, ← integral_mul_const]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply norm_integral_le_of_norm_le (hb.mul_const B)
  refine Eventually.of_forall fun u => ?_
  induction u using Quotient.inductionOn with
  | _ x =>
    dsimp only [b, w, weightedOrbit]
    split
    · change ‖(1 : ℂ) * f.val.val ((rationalTwist Y.φ).conj x p.val)‖ ≤
        (∑ j ∈ t, ‖(1 : ℂ) * j.1.val ((rationalTwist Y.φ).conj x p.val)‖) * B
      simp only [one_mul]
      exact ht f _
    · simp

private theorem aux_continuous (p : Regular Y.φ) :
    Continuous[(A).topology, _] (individual Y.S Y.W Y.k p) := by
  apply ((A).continuous_iff _).mpr
  intro K
  let _ := (A).stageTopology K
  let P := (A).derivatives.comp ((A).stage K).subtype
  let _ : IsTopologicalAddGroup ((A).stage K) := isTopologicalAddGroup_induced P
  let F := (individual Y.S Y.W Y.k p).comp ((A).stage K).subtype
  obtain ⟨L, c, -, hc⟩ := aux_stage Y p K
  have hP : Continuous P := continuous_induced_dom
  have hw : Continuous (fun f => c * ‖P f [] L‖) :=
    continuous_const.mul ((continuous_apply L).comp ((continuous_apply []).comp hP)).norm
  change Continuous F
  refine continuous_of_tendsto_nhds_zero F ?_
  apply squeeze_zero_norm (a := fun f => c * ‖P f [] L‖) hc
  simpa using hw.tendsto 0

private theorem stable_continuous (p : Regular Y.φ) : Continuous (Y.orbital.tests.eval p) := by
  apply (Y.orbital.continuous_iff _).mpr
  let _ : TopologicalSpace (A).tests := (A).topology
  change Continuous (fun f : (A).tests => stable Y.S Y.W Y.k Y.T p f)
  simp only [stable, LinearMap.sum_apply]
  exact continuous_finsetSum _ (fun q _ => aux_continuous Y q)

/-- The regular stable forms define continuous distributions on the auxiliary quotient. -/
theorem realStableRegular : RealStableRegularStatement := by
  intro Y p
  let d : Y.SI →L[ℂ] ℂ := ⟨Y.orbital.tests.eval p, stable_continuous Y p⟩
  have he (f : (aux Y.S Y.W).tests) : d (Y.orbital.proj f) =
      ∑ q ∈ (Y.T p).reps, individual Y.S Y.W Y.k q f := by
    change stable Y.S Y.W Y.k Y.T p f = _
    rw [stable, LinearMap.sum_apply]
  have hs : d ∈ Y.orbital.supported (realStableOrbits Y p) := by
    intro f hf
    refine (he f).trans ?_
    refine Finset.sum_eq_zero fun q hq => individual_zero Y.S Y.W Y.k q f fun x => ?_
    exact image_eq_zero_of_notMem_tsupport (f := Y.orbital.value f)
      (x := (rationalTwist Y.φ).conj x q.val)
      (fun hx => Set.disjoint_left.mp hf hx (Set.mem_iUnion₂.mpr ⟨q, hq, x, rfl⟩))
  refine ⟨aux_stage Y p, ((realAuxiliary Y).continuous_iff _).mpr (aux_continuous Y p),
    d, rfl, hs, he, fun U hU => ?_⟩
  have h := Y.orbital.supported_mono hU hs
  refine ⟨h, ⟨(fun q : Regular Y.φ => Y.E.project q.val) '' (Y.T p).reps,
    (Y.T p).reps.finite_toSet.image _, ?_⟩, fun f hf => h f hf⟩
  intro f hf
  apply hs f
  apply Set.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨q, hq, a, rfl⟩ := Set.mem_iUnion₂.mp hx'
  exact Set.disjoint_left.mp hf hx (Set.mem_iUnion₂.mpr
    ⟨_, ⟨q, hq, rfl⟩, Y.E.project a, Subgroup.mem_top _, (Y.E.project_conj _ _).symm⟩)

end Langlands.Stabilization.Local.WeightedReal
