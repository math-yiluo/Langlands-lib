import Langlands.Stabilization.Geometric.SL2TraceZero
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Trace zero in the support of a right-finite function -/

open scoped MatrixGroups Topology
open Matrix Polynomial Filter

noncomputable section
namespace Langlands.Stabilization.Geometric

/-- Functions in a finite-dimensional space that vanish near `x` vanish on a
common neighbourhood of `x`. -/
theorem uniform_zero_near_of_fg {G : Type*} [TopologicalSpace G]
    {W : Submodule ℂ (G → ℂ)} (hW : W.FG) (x : G) :
    ∀ᶠ y in 𝓝 x, ∀ g ∈ W, g =ᶠ[𝓝 x] 0 → g y = 0 := by
  let S := {g : G → ℂ | g ∈ W ∧ g =ᶠ[𝓝 x] 0}
  have h : Submodule.span ℂ S ≤ W := Submodule.span_le.mpr fun _ hg => hg.1
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp (hW.of_le h)
  have ev : ∀ᶠ y in 𝓝 x, ∀ g ∈ s, g y = 0 :=
    (eventually_all_finset s).mpr fun g hg => (hs hg).2
  filter_upwards [ev] with y hy g hg hzero
  have hmem : g ∈ Submodule.span ℂ S := Submodule.subset_span ⟨hg, hzero⟩
  rw [hspan] at hmem
  have hle : Submodule.span ℂ (s : Set (G → ℂ)) ≤
      LinearMap.ker (LinearMap.proj y : (G → ℂ) →ₗ[ℂ] ℂ) :=
    Submodule.span_le.mpr fun u hu => hy u hu
  exact hle hmem

/-- Topological support is invariant along a connected family of right
translations whose action on the given function spans a finite-dimensional space. -/
theorem tsupport_right_family {G T : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace T] [PreconnectedSpace T]
    {f : G → ℂ} {k : T → G} (hk : Continuous k)
    {W : Submodule ℂ (G → ℂ)} (hW : W.FG) (hmem : ∀ t, (fun x => f (x * k t)) ∈ W)
    {x : G} {a : T} (ha : x * k a ∈ tsupport f) (t : T) :
    x * k t ∈ tsupport f := by
  let P := {s | x * k s ∈ tsupport f}
  have hc : IsClosed P := (isClosed_tsupport f).preimage (continuous_const.mul hk)
  have ho : IsOpen P := by
    refine isOpen_iff_mem_nhds.mpr fun s hs => ?_
    have hcont : Continuous (fun p : G × T => p.1 * (k p.2)⁻¹) :=
      continuous_fst.mul (hk.comp continuous_snd).inv
    have ht : Tendsto (fun p : G × T => p.1 * (k p.2)⁻¹)
        (𝓝 (x * k s, s)) (𝓝 x) := by
      simpa using hcont.continuousAt (x := (x * k s, s)) |>.tendsto
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp
      (ht.eventually (uniform_zero_near_of_fg hW x))
    refine Filter.mem_of_superset hV fun u hu => ?_
    by_contra h
    have hz : (fun y => f (y * k u)) =ᶠ[𝓝 x] 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto
        (continuousAt_id.mul continuousAt_const)
    refine (notMem_tsupport_iff_eventuallyEq (f := f) (x := x * k s)).mpr ?_ hs
    filter_upwards [hU] with y hy
    have hval := hUV (a := (y, u)) ⟨hy, hu⟩ _ (hmem u) hz
    simpa using hval
  have hp : P = Set.univ := IsClopen.eq_univ ⟨hc, ho⟩ ⟨a, ha⟩
  exact show t ∈ P from hp.symm ▸ Set.mem_univ t

private def rotation (t : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.cos t, -Real.sin t; Real.sin t, Real.cos t], by
    rw [det_fin_two_of]
    nlinarith [Real.sin_sq_add_cos_sq t]⟩

private theorem continuous_rotation : Continuous rotation := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

private theorem rotation_orthogonal (t : ℝ) :
    (rotation t).val.transpose * (rotation t).val = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

private theorem rotation_zero : rotation 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation]

private theorem exists_zero_trace (x : SL(2, ℝ)) :
    ∃ t, (x * rotation t).val.trace = 0 := by
  let g := fun t => (x * rotation t).val.trace
  have hg : Continuous g := by
    have hc : Continuous (fun t => (x * rotation t).val) :=
      continuous_subtype_val.comp (continuous_const.mul continuous_rotation)
    simp only [g, Matrix.trace_fin_two]
    exact (hc.matrix_elem 0 0).add (hc.matrix_elem 1 1)
  have hneg : g Real.pi = -g 0 := by
    change (x.val * (rotation Real.pi).val).trace = -(x.val * (rotation 0).val).trace
    simp [rotation, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  change (0 : ℝ) ∈ Set.range g
  rcases le_total (g 0) 0 with h | h
  · exact intermediate_value_univ 0 Real.pi hg ⟨h, by linarith⟩
  · exact intermediate_value_univ Real.pi 0 hg ⟨by linarith, h⟩

private def adMatrix (a b c d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a * d + b * c, -a * c, b * d;
     -2 * a * b, a ^ 2, -b ^ 2;
     2 * c * d, -c ^ 2, d ^ 2]

private theorem conjugation (x : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 3 → ℝ) :
    let H := fun w : Fin 3 → ℝ => !![w 0, w 1; w 2, -w 0]
    x * H v * x.adjugate = H (adMatrix (x 0 0) (x 0 1) (x 1 0) (x 1 1) *ᵥ v) := by
  dsimp only
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, adMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 800000 in
private theorem shifted_charpoly (a b c : ℝ) :
    (adMatrix a b c (-a) - 1).charpoly =
      (X + 1 - C (a * (-a) - b * c)) * (X + 1 + C (a * (-a) - b * c)) ^ 2 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [adMatrix, map_ofNat]
  ring

/-- The obstruction on the real special linear group. -/
theorem sl2TraceZero : SL2TraceZeroStatement := by
  intro f hf h
  obtain ⟨W, hW, hmem⟩ := h
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hf
  have hy' : y * rotation 0 ∈ tsupport f := by
    rw [rotation_zero, mul_one]
    exact subset_tsupport f hy
  obtain ⟨t, ht⟩ := exists_zero_trace y
  let x := y * rotation t
  refine ⟨x, tsupport_right_family continuous_rotation hW
    (fun s => hmem _ (rotation_orthogonal s)) hy' t, ht,
    adMatrix (x.val 0 0) (x.val 0 1) (x.val 1 0) (x.val 1 1), conjugation x.val, ?_⟩
  have hd : x.val 1 1 = -x.val 0 0 := by
    change x.val.trace = 0 at ht
    rw [trace_fin_two] at ht
    exact eq_neg_of_add_eq_zero_right ht
  have hdet : x.val.det = 1 := x.property
  rw [Matrix.det_fin_two, hd] at hdet
  rw [hd, shifted_charpoly, hdet, map_one]
  ring

end Langlands.Stabilization.Geometric
