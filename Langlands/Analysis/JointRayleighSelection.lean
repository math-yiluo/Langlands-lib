import Langlands.Analysis.RayleighMomentFilter
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-! # Joint selection for asymptotically commuting symmetric operators -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Analysis

open Filter Topology
open scoped RealInnerProductSpace

variable {N ι V H : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A family of operators on a common domain with a symmetric pairing induced
by a linear map to a real inner product space. The parameter may vary along a filter. -/
structure RayleighSystem (N ι V H : Type*) [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  incl : V →ₗ[ℝ] H
  op : ι → N → Module.End ℝ V
  symm : ∀ i n u v, ⟪incl (op i n u), incl v⟫ = ⟪incl u, incl (op i n v)⟫

namespace RayleighSystem

variable (D : RayleighSystem N ι V H)

/-- A real perturbation in one operator direction followed by constant rescaling. -/
def shift (i : ι) (s r : ℝ) (x : N × V) : N × V :=
  (x.1, r • (x.2 + s • D.op i x.1 x.2))

/-- Any perturbation on a finer filter that has asymptotically unit length
remains admissible for the original filter. -/
def Stable (F : Filter (N × V)) : Prop :=
  ∀ (G : Filter (N × V)), G ≤ F → ∀ i s r,
    Tendsto (fun x => ‖D.incl (D.shift i s r x).2‖ ^ 2) G (𝓝 1) →
    Tendsto (D.shift i s r) G F

/-- Error in a putative eigenvector equation, measured in the ambient space. -/
def defect (i : ι) (a : ℝ) (x : N × V) : H :=
  D.incl (D.op i x.1 x.2 - a • x.2)

private def first (i : ι) (x : N × V) := ⟪D.incl x.2, D.incl (D.op i x.1 x.2)⟫
private def second (i : ι) (x : N × V) := ‖D.incl (D.op i x.1 x.2)‖ ^ 2
private def third (i : ι) (x : N × V) :=
  ⟪D.incl (D.op i x.1 x.2), D.incl (D.op i x.1 (D.op i x.1 x.2))⟫

private theorem shift_norm (i : ι) (s r : ℝ) (x : N × V) :
    ‖D.incl (D.shift i s r x).2‖ ^ 2 =
      r ^ 2 * (‖D.incl x.2‖ ^ 2 + 2 * s * D.first i x + s * s * D.second i x) := by
  simp only [shift, first, second, ← real_inner_self_eq_norm_sq, map_smul, map_add,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (D.incl x.2) (D.incl (D.op i x.1 x.2))]
  ring

private theorem shift_first (i : ι) (s r : ℝ) (x : N × V) :
    D.first i (D.shift i s r x) =
      r ^ 2 * (D.first i x + 2 * s * D.second i x + s * s * D.third i x) := by
  simp only [shift, first, second, third, ← real_inner_self_eq_norm_sq, map_smul, map_add,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [← D.symm i x.1 x.2 (D.op i x.1 x.2)]
  ring

private theorem defect_norm (i : ι) (a : ℝ) (x : N × V) :
    ‖D.defect i a x‖ ^ 2 = D.second i x - 2 * a * D.first i x + a ^ 2 * ‖D.incl x.2‖ ^ 2 := by
  simp only [defect, first, second, ← real_inner_self_eq_norm_sq, map_smul, map_sub,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (D.incl x.2) (D.incl (D.op i x.1 x.2))]
  ring

variable {D} {F : Filter (N × V)}

private theorem Stable.cluster (h : D.Stable F) (i : ι) (G : Filter (N × V)) [G.NeBot]
    (hle : G ≤ F) (a b c : ℝ) (hu : Tendsto (fun x => ‖D.incl x.2‖ ^ 2) F (𝓝 1))
    (ha : Tendsto (D.first i) G (𝓝 a)) (hb : Tendsto (D.second i) G (𝓝 b))
    (hc : Tendsto (D.third i) G (𝓝 c)) (s : ℝ) (hs : 0 < 1 + 2 * s * a + s * s * b) :
    MapClusterPt (rayleighMomentQuotient a b c s) F (D.first i) := by
  let r := (Real.sqrt (1 + 2 * s * a + s * s * b))⁻¹
  have hr : r ^ 2 = (1 + 2 * s * a + s * s * b)⁻¹ := by
    unfold r
    rw [inv_pow, Real.sq_sqrt hs.le]
  have he : Tendsto (D.shift i s r) G F := by
    apply h G hle
    simp_rw [shift_norm]
    have ht := (((hu.mono_left hle).add (ha.const_mul (2*s))).add (hb.const_mul (s*s))).const_mul (r^2)
    simpa only [hr, inv_mul_cancel₀ hs.ne'] using ht
  apply MapClusterPt.of_comp he
  apply Tendsto.mapClusterPt
  simp only [Function.comp_def, shift_first, rayleighMomentQuotient, div_eq_mul_inv]
  rw [mul_comm _ (_ : ℝ)⁻¹, ← hr]
  exact ((ha.add (hb.const_mul (2*s))).add (hc.const_mul (s*s))).const_mul _

omit [InnerProductSpace ℝ H] in
private theorem tendsto_zero_of_norm_sq {α : Type*} {L : Filter α} {f : α → H}
    (h : Tendsto (fun x => ‖f x‖ ^ 2) L (𝓝 0)) : Tendsto f L (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h.sqrt

/-- Select an approximate eigenvalue for one direction. -/
theorem Stable.select [F.NeBot] (h : D.Stable F) (i : ι)
    (hu : Tendsto (fun x => ‖D.incl x.2‖ ^ 2) F (𝓝 1))
    (hb : ∀ᶠ x in F, ‖D.incl (D.op i x.1 x.2)‖ ≤ 2)
    (hc : ∀ᶠ x in F, ‖D.incl (D.op i x.1 (D.op i x.1 x.2))‖ ≤ 2) :
    ∃ (a : ℝ) (G : Filter (N × V)), G.NeBot ∧ G ≤ F ∧ Tendsto (D.defect i a) G (𝓝 0) := by
  have hA : ∀ᶠ x in F, |D.first i x| ≤ 4 := by
    filter_upwards [hb, hu.eventually (gt_mem_nhds (show (1:ℝ) < 4 by norm_num))] with x hx hy
    apply (abs_real_inner_le_norm _ _).trans
    have hz : ‖D.incl x.2‖ ≤ 2 := by nlinarith [show ‖D.incl x.2‖ ^ 2 < 4 from hy]
    exact (mul_le_mul hz hx (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hB : ∀ᶠ x in F, |D.second i x| ≤ 4 := by
    filter_upwards [hb] with x hx
    rw [second, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (D.incl (D.op i x.1 x.2))]
  have hC : ∀ᶠ x in F, |D.third i x| ≤ 4 := by
    filter_upwards [hb, hc] with x hx hy
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hx hy (norm_nonneg _) (by norm_num)).trans (by norm_num))
  obtain ⟨G, hG, hle, ha, hb'⟩ := exists_rayleighMoment_refinement F (D.first i) (D.second i)
    (D.third i) ⟨_, hA⟩ ⟨_, hB⟩ ⟨_, hC⟩ fun G _ hle a b c => h.cluster i G hle a b c hu
  let a := limsup (D.first i) F
  refine ⟨a, G, hG, hle, tendsto_zero_of_norm_sq ?_⟩
  simp_rw [defect_norm]
  have ht := (hb'.sub (ha.const_mul (2*a))).add ((hu.mono_left hle).const_mul (a^2))
  convert ht using 2
  dsimp [a]
  ring

/-- Symmetry propagates a vanishing error through one operator when two
applications of that operator remain bounded. -/
theorem tendsto_op_zero {α : Type*} {L : Filter α} {n : α → N} {v : α → V}
    (D : RayleighSystem N ι V H) (i : ι) (hv : Tendsto (fun x => D.incl (v x)) L (𝓝 0))
    (hb : ∃ K : ℝ, ∀ᶠ x in L, ‖D.incl (D.op i (n x) (D.op i (n x) (v x)))‖ ≤ K) :
    Tendsto (fun x => D.incl (D.op i (n x) (v x))) L (𝓝 0) := by
  obtain ⟨K, hK⟩ := hb
  apply tendsto_zero_of_norm_sq
  have ht : Tendsto (fun x => ‖D.incl (v x)‖ * K) L (𝓝 0) := by
    simpa using hv.norm.mul_const K
  refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ ht
  filter_upwards [hK] with x hx
  rw [← real_inner_self_eq_norm_sq, D.symm]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

variable (D) in
/-- The bounds through third order used to transport a defect. -/
def IterateBounds (F : Filter (N × V)) : Prop :=
  (∀ i, ∀ᶠ x in F, ‖D.incl (D.op i x.1 x.2)‖ ≤ 2) ∧
  (∀ i, ∀ᶠ x in F, ‖D.incl (D.op i x.1 (D.op i x.1 x.2))‖ ≤ 2) ∧
  (∀ i j, ∀ᶠ x in F, ‖D.incl (D.op i x.1 (D.op i x.1 (D.op j x.1 x.2)))‖ ≤ 2)

variable (D) in
/-- Pairwise commutators vanish in the ambient space. -/
def CommutesInLimit (F : Filter (N × V)) : Prop :=
  ∀ i j, Tendsto (fun x => D.incl (D.op i x.1 (D.op j x.1 x.2) -
    D.op j x.1 (D.op i x.1 x.2))) F (𝓝 0)

private theorem Stable.restrict (h : D.Stable F) (hb : D.IterateBounds F)
    (hc : D.CommutesInLimit F) (i : ι) (a : ℝ) :
    D.Stable (F ⊓ comap (D.defect i a) (𝓝 0)) := by
  intro G hle j s r hu
  have hGF := hle.trans inf_le_left
  have hv : Tendsto (D.defect i a) G (𝓝 0) := tendsto_iff_comap.mpr (hle.trans inf_le_right)
  have he := D.tendsto_op_zero (n := Prod.fst) (v := fun x => D.op i x.1 x.2 - a • x.2) j
    (L := G) hv (by
      refine ⟨2 + |a| * 2, ?_⟩
      filter_upwards [(hb.2.1 j).filter_mono hGF, (hb.2.2 j i).filter_mono hGF] with x hx hy
      simp only [map_sub, map_smul]
      apply (norm_sub_le _ _).trans
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add hy (mul_le_mul_of_nonneg_left hx (abs_nonneg _)))
  have hm := (hc i j).mono_left hGF
  refine tendsto_inf.mpr ⟨h G hGF j s r hu, tendsto_comap_iff.mpr ?_⟩
  have ht := (hv.add ((he.add hm).const_smul s)).const_smul r
  simp only [zero_add, smul_zero] at ht
  apply ht.congr'
  filter_upwards with x
  simp only [Function.comp_apply, defect, shift, map_sub, map_smul, map_add]
  module

/-- For a finite family, select all approximate eigenvalues on the same
nontrivial finer filter, assuming the unit condition, stability, bounded
iterates through order three and vanishing pairwise commutators. -/
theorem Stable.select_joint [Finite ι] [F.NeBot] (h : D.Stable F)
    (hu : Tendsto (fun x => ‖D.incl x.2‖ ^ 2) F (𝓝 1))
    (hb : D.IterateBounds F) (hc : D.CommutesInLimit F) :
    ∃ (a : ι → ℝ) (G : Filter (N × V)), G.NeBot ∧ G ≤ F ∧
      ∀ i, Tendsto (D.defect i (a i)) G (𝓝 0) := by
  classical
  let := Fintype.ofFinite ι
  suffices aux : ∀ t : Finset ι, ∃ (a : ι → ℝ) (G : Filter (N × V)),
      G.NeBot ∧ G ≤ F ∧ D.Stable G ∧ ∀ i ∈ t, Tendsto (D.defect i (a i)) G (𝓝 0) by
    obtain ⟨a, G, hG, hle, _, ha⟩ := aux Finset.univ
    exact ⟨a, G, hG, hle, fun i => ha i (Finset.mem_univ _)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨0, F, inferInstance, le_rfl, h, by simp⟩
  | @insert i t hi ih =>
    obtain ⟨a, G, hG, hle, hs, ha⟩ := ih
    have hb' : D.IterateBounds G := ⟨fun j => (hb.1 j).filter_mono hle,
      fun j => (hb.2.1 j).filter_mono hle, fun j k => (hb.2.2 j k).filter_mono hle⟩
    have hc' : D.CommutesInLimit G := fun j k => (hc j k).mono_left hle
    obtain ⟨b, L, hL, hLG, hd⟩ := hs.select i (hu.mono_left hle) (hb'.1 i) (hb'.2.1 i)
    refine ⟨Function.update a i b, _, neBot_of_le (le_inf hLG (tendsto_iff_comap.mp hd)), ?_,
      hs.restrict hb' hc' i b, ?_⟩
    · exact inf_le_left.trans hle
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [Function.update_self]
        exact tendsto_iff_comap.mpr inf_le_right
      · rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
        exact (ha j hj).mono_left inf_le_left

end RayleighSystem
end Langlands.Analysis
