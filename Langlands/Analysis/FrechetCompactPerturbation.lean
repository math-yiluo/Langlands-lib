import Langlands.Analysis.FrechetCompactLifting
import Langlands.Analysis.FrechetFiniteCodimension
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! # Compact perturbations of surjective Fréchet space operators -/

open Bornology Filter Set
open scoped Pointwise Topology Uniformity

set_option autoImplicit false

namespace Langlands.Analysis

universe u v

/-- If adding a compact operator to a continuous linear map between Fréchet spaces gives a
surjection, the original map has closed range of finite codimension. The target's Baire
property is sufficient in place of its completeness. -/
def FrechetCompactPerturbationStatement : Prop :=
  ∀ {E : Type u} {F : Type v} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [FirstCountableTopology E] [CompleteSpace E]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [FirstCountableTopology F] [T2Space F] [BaireSpace F]
    (T J : E →L[ℝ] F), Function.Surjective (T + J) → IsCompactOperator J →
      FiniteDimensional ℝ (F ⧸ T.toLinearMap.range) ∧ IsClosed (range T)

section Summation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

private theorem isVonNBounded_convexHull {B : Set E} (hB : IsVonNBounded ℝ B) :
    IsVonNBounded ℝ (convexHull ℝ B) := by
  rw [isVonNBounded_iff_tendsto_smallSets_nhds, tendsto_smallSets_iff]
  intro O hO
  obtain ⟨V, ⟨h0, hopen, hV⟩, hVO⟩ := (nhds_hasBasis_absConvex_open ℝ E).mem_iff.mp hO
  filter_upwards [tendsto_smallSets_iff.mp hB.tendsto_smallSets_nhds V (hopen.mem_nhds h0)] with a ha
  rw [← convexHull_smul]
  exact (convexHull_min ha hV.2).trans hVO

private theorem cauchySeq_sum_half_pow_smul (x : ℕ → E) (hx : IsVonNBounded ℝ (range x)) :
    CauchySeq (fun n => ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i • x i) := by
  let C := convexHull ℝ (insert 0 (range x))
  have hC : IsVonNBounded ℝ C := isVonNBounded_convexHull ((isVonNBounded_insert _).2 hx)
  have hCx (n : ℕ) : x n ∈ C := subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_range_self n))
  let s (n : ℕ) := ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i • x i
  have htail (n m : ℕ) (hnm : n ≤ m) : s m - s n ∈ (2 * (1 / 2 : ℝ) ^ n) • C := by
    refine Nat.decreasingInduction'
      (P := fun k => s m - s k ∈ (2 * (1 / 2 : ℝ) ^ k) • C) (fun k _ _ ih => ?_) hnm ?_
    · obtain ⟨z, hz, he⟩ := ih
      change (2 * (1 / 2 : ℝ) ^ (k + 1)) • z = s m - s (k + 1) at he
      have hm : (1 / 2 : ℝ) • x k + (1 / 2 : ℝ) • z ∈ C :=
        convex_convexHull ℝ _ (hCx k) hz (by norm_num) (by norm_num) (by norm_num)
      refine ⟨_, hm, ?_⟩
      change (2 * (1 / 2 : ℝ) ^ k) • ((1 / 2 : ℝ) • x k + (1 / 2 : ℝ) • z) = s m - s k
      have ha : (2 * (1 / 2 : ℝ) ^ k) * (1 / 2) = (1 / 2 : ℝ) ^ k := by ring
      have hb : (2 * (1 / 2 : ℝ) ^ (k + 1)) = (1 / 2 : ℝ) ^ k := by rw [pow_succ]; ring
      rw [smul_add, smul_smul, smul_smul, ha, ← hb, he]
      simp only [s, Finset.sum_range_succ]
      rw [hb]
      abel
    · have h0 : (0 : E) ∈ C := subset_convexHull ℝ _ (mem_insert _ _)
      exact ⟨0, h0, by simp⟩
  have hscalar : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num))
  have hscale := tendsto_smallSets_iff.mp (hC.tendsto_smallSets_nhds.comp hscalar)
  have hb : (𝓤 E).HasBasis (fun O : Set E => O ∈ 𝓝 0) fun O =>
      (fun p : E × E => p.1 - p.2) ⁻¹' O := by
    rw [uniformity_eq_comap_nhds_zero_swapped]
    exact (𝓝 (0 : E)).basis_sets.comap _
  apply hb.cauchySeq_iff'.mpr
  intro O hO
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hscale O hO)
  exact ⟨N, fun m hm => hN N le_rfl (htail N m hm)⟩

end Summation

/-- Compact lifting and a convergent sequence of corrections give a finite-dimensional
supplement to the range. -/
theorem frechetCompactPerturbation : FrechetCompactPerturbationStatement.{u, v} := by
  classical
  intro E F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T J hsurj hJ
  let Q : E →L[ℝ] F := T + J
  have hQopen : IsOpenMap Q := frechetOpenMapping E F Q hsurj
  obtain ⟨K, hK, hU⟩ := hJ
  let U := J ⁻¹' K
  have h0 : (0 : E) ∈ interior U := mem_interior_iff_mem_nhds.mpr hU
  obtain ⟨L, hL, hQL⟩ := exists_compact_lift_of_isOpenMap Q hQopen hsurj hK
  let W (p : L) := (fun z : E => (2 : ℝ) • (z - p.val)) ⁻¹' interior U
  have hW (p : L) : IsOpen (W p) :=
    isOpen_interior.preimage (continuous_const.smul (continuous_id.sub continuous_const))
  have hcover : L ⊆ ⋃ p, W p := by
    intro z hz
    refine mem_iUnion.mpr ⟨⟨z, hz⟩, ?_⟩
    change (2 : ℝ) • (z - z) ∈ interior U
    simpa only [sub_self, smul_zero] using h0
  obtain ⟨s, hs⟩ := hL.elim_finite_subcover W hW hcover
  let P : Set E := Subtype.val '' (s : Set L)
  let S := Submodule.span ℝ (Q '' P)
  let R := T.toLinearMap.range
  have : FiniteDimensional ℝ S := .span_of_finite ℝ (s.finite_toSet.image Subtype.val |>.image Q)
  have hS : IsClosed (S : Set F) := S.closed_of_finiteDimensional
  let D : Set E := (2 : ℝ) • (L - L)
  have hD : IsCompact D := by
    change IsCompact ((fun x : E => (2 : ℝ) • x) '' image2 (· - ·) L L)
    rw [← image_prod]
    exact ((hL.prod hL).image (continuous_fst.sub continuous_snd)).image
      (continuous_const_smul _)
  have hstep (x : U) : ∃ x' : U, x'.val ∈ D ∧
      Q x.val - T x.val - (1 / 2 : ℝ) • Q x'.val ∈ S := by
    have hx : J x.val ∈ Q '' L := hQL.symm ▸ x.prop
    obtain ⟨z, hz, hzQ⟩ := hx
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp (hs hz)
    let x' := (2 : ℝ) • (z - p.val)
    refine ⟨⟨x', interior_subset hzp⟩, ⟨_, ⟨_, hz, _, p.prop, rfl⟩, rfl⟩, ?_⟩
    have hpP : p.val ∈ P := ⟨p, hp, rfl⟩
    have hQx' : (1 / 2 : ℝ) • Q x' = Q z - Q p.val := by
      rw [← map_smul]
      simp only [x', smul_smul]
      rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, map_sub]
    change T x.val + J x.val - T x.val - (1 / 2 : ℝ) • Q x' ∈ S
    rw [add_sub_cancel_left, hQx', ← hzQ, sub_sub_cancel]
    exact Submodule.subset_span (mem_image_of_mem Q hpP)
  have hsmall : Q '' U ⊆ (R ⊔ S : Submodule ℝ F) := by
    rintro _ ⟨x₀, hx₀, rfl⟩
    let x : ℕ → U := Nat.rec ⟨x₀, hx₀⟩ (fun _ x => (hstep x).choose)
    have hb : IsVonNBounded ℝ (range fun n => (x n).val) := by
      apply ((hD.insert x₀).isVonNBounded (𝕜 := ℝ)).subset
      rintro _ ⟨n, rfl⟩
      cases n with
      | zero => exact mem_insert _ _
      | succ n => exact mem_insert_of_mem _ (hstep (x n)).choose_spec.1
    let a (n : ℕ) := (1 / 2 : ℝ) ^ n
    let b (n : ℕ) := a n • (x n).val
    let c (n : ℕ) := ∑ i ∈ Finset.range n, b i
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_sum_half_pow_smul (fun n => (x n).val) hb)
    have hba : Tendsto a atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hb0 : Tendsto b atTop (𝓝 0) := hb.smul_tendsto_zero
      (Eventually.of_forall fun n => mem_range_self n) hba
    have hc (n : ℕ) : Q x₀ - T (c n) - Q (b n) ∈ S := by
      induction n with
      | zero => simp [c, b, a, x]
      | succ n ih =>
        have hδ := S.smul_mem (a n) (hstep (x n)).choose_spec.2
        convert S.add_mem ih hδ using 1
        simp only [c, Finset.sum_range_succ, b, map_add, a, pow_succ, map_smul, smul_sub,
          smul_smul]
        abel
    have hQc : Tendsto (fun n => Q (b n)) atTop (𝓝 0) :=
      (Q.continuous.tendsto' 0 0 Q.map_zero).comp hb0
    have hTc : Tendsto (fun n => T (c n)) atTop (𝓝 (T z)) :=
      (T.continuous.tendsto _).comp hz
    have hdiff : Q x₀ - T z ∈ S := by
      change Q x₀ - T z ∈ (S : Set F)
      simpa only [sub_zero] using hS.mem_of_tendsto
        ((tendsto_const_nhds.sub hTc).sub hQc) (Eventually.of_forall hc)
    have hzR : T z ∈ R := ⟨z, rfl⟩
    have hzsum := (R ⊔ S).add_mem ((le_sup_left : R ≤ R ⊔ S) hzR)
      ((le_sup_right : S ≤ R ⊔ S) hdiff)
    change T z + (Q x₀ - T z) ∈ (R ⊔ S : Submodule ℝ F) at hzsum
    rwa [add_comm, sub_add_cancel] at hzsum
  have hQU : Q '' U ∈ 𝓝 0 := by
    refine mem_of_superset ((hQopen _ isOpen_interior).mem_nhds ⟨0, h0, Q.map_zero⟩) ?_
    exact image_mono interior_subset
  have hRS : R ⊔ S = ⊤ := (R ⊔ S).eq_top_of_nonempty_interior'
    ⟨0, mem_interior_iff_mem_nhds.mpr (mem_of_superset hQU hsmall)⟩
  have honto : Function.Surjective (R.mkQ.domRestrict S) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_domRestrict, Submodule.map_mkQ_eq_top]
    exact hRS
  have : FiniteDimensional ℝ (F ⧸ R) := Module.Finite.of_surjective _ honto
  exact ⟨inferInstance, isClosed_range_of_finite_cokernel T⟩

end Langlands.Analysis
