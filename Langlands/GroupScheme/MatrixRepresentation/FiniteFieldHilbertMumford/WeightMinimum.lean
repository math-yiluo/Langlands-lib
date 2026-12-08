import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Convex

/-! # The least-norm vector satisfying weight bounds -/

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace Langlands.Analysis

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The feasible region for affine lower bounds on a family of weights. -/
def weightRegion (w : J → E →L[ℝ] ℝ) (b : J → ℝ) : Set E :=
  {x | ∀ j, b j ≤ w j x}

theorem weightRegion_convex (w : J → E →L[ℝ] ℝ) (b : J → ℝ) :
    Convex ℝ (weightRegion w b) := by
  intro x hx y hy a c ha hc hac j
  have hxa := mul_le_mul_of_nonneg_left (hx j) ha
  have hyc := mul_le_mul_of_nonneg_left (hy j) hc
  simp only [map_add, map_smul, smul_eq_mul]
  have h := add_le_add hxa hyc
  rw [← add_mul, hac, one_mul] at h
  exact h

theorem weightRegion_closed (w : J → E →L[ℝ] ℝ) (b : J → ℝ) :
    IsClosed (weightRegion w b) := by
  have h : weightRegion w b = ⋂ j, {x : E | b j ≤ w j x} := by
    ext x
    simp [weightRegion]
  rw [h]
  exact isClosed_iInter fun j => isClosed_le continuous_const (w j).continuous

/-- Strict feasibility for finitely many weights implies normalized feasibility. -/
theorem weightRegion_nonempty_of_positive [Fintype J] (w : J → E →L[ℝ] ℝ)
    {x : E} (hx : ∀ j, 0 < w j x) : (weightRegion w (fun _ => 1)).Nonempty := by
  classical
  let a := ∑ j : J, (w j x)⁻¹
  refine ⟨a • x, fun j => ?_⟩
  have h : (w j x)⁻¹ ≤ a :=
    Finset.single_le_sum (fun i _ => inv_nonneg.mpr (hx i).le) (Finset.mem_univ j)
  have h' := mul_le_mul_of_nonneg_right h (hx j).le
  rw [inv_mul_cancel₀ (hx j).ne'] at h'
  simpa only [map_smul, smul_eq_mul] using h'

/-- The closest point to zero in a nonempty weight region is unique. -/
theorem existsUnique_leastNorm_weightRegion [CompleteSpace E]
    (w : J → E →L[ℝ] ℝ) (b : J → ℝ) (hne : (weightRegion w b).Nonempty) :
    ∃! x, x ∈ weightRegion w b ∧ ∀ y ∈ weightRegion w b, ‖x‖ ≤ ‖y‖ := by
  let A := weightRegion w b
  have hconv := weightRegion_convex w b
  have hc := (weightRegion_closed w b).isComplete
  obtain ⟨x, hx, hi⟩ := exists_norm_eq_iInf_of_complete_convex hne hc hconv (0 : E)
  have hbdd : BddBelow (Set.range fun z : A => ‖(0 : E) - (z : E)‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩
  have hmin (y : E) (hy : y ∈ A) : ‖x‖ ≤ ‖y‖ := by
    have h : (⨅ z : A, ‖(0 : E) - (z : E)‖) ≤ ‖(0 : E) - y‖ :=
      ciInf_le hbdd ⟨y, hy⟩
    change ‖(0 : E) - x‖ = ⨅ z : A, ‖(0 : E) - (z : E)‖ at hi
    rw [← hi] at h
    simpa only [zero_sub, norm_neg] using h
  refine ⟨x, ⟨hx, hmin⟩, fun y ⟨hy, hymin⟩ => ?_⟩
  have hxy : ‖x‖ = ‖y‖ := le_antisymm (hmin y hy) (hymin x hx)
  by_contra hne'
  have hm : (1 / 2 : ℝ) • (x + y) ∈ A := by
    rw [smul_add]
    exact hconv hx hy (by norm_num) (by norm_num) (by norm_num)
  exact (not_lt_of_ge (hmin _ hm)) ((norm_midpoint_lt_iff hxy).mpr (Ne.symm hne'))

/-- A norm-minimizer is orthogonal to every direction annihilated by all
the active weights. -/
theorem inner_eq_zero_of_active_weights [Finite J] (w : J → E →L[ℝ] ℝ) (b : J → ℝ)
    {x y : E} (hx : x ∈ weightRegion w b)
    (hmin : ∀ z ∈ weightRegion w b, ‖x‖ ≤ ‖z‖)
    (hy : ∀ j, w j x = b j → w j y = 0) : inner ℝ x y = 0 := by
  let A := weightRegion w b
  let : Nonempty A := ⟨⟨x, hx⟩⟩
  have hbdd : BddBelow (Set.range fun z : A => ‖(0 : E) - (z : E)‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩
  have hi : ‖(0 : E) - x‖ = ⨅ z : A, ‖(0 : E) - (z : E)‖ := by
    apply le_antisymm
    · apply le_ciInf
      intro z
      simpa only [zero_sub, norm_neg] using hmin z z.property
    · exact ciInf_le hbdd ⟨x, hx⟩
  have hp := (norm_eq_iInf_iff_real_inner_le_zero (weightRegion_convex w b) hx).mp hi
  have hclose : ∀ᶠ t : ℝ in 𝓝 0, x + t • y ∈ A := by
    change ∀ᶠ t : ℝ in 𝓝 0, ∀ j, b j ≤ w j (x + t • y)
    apply eventually_all.mpr
    intro j
    by_cases hj : w j x = b j
    · exact Filter.Eventually.of_forall fun t => by
        simp only [map_add, map_smul, hj, hy j hj, smul_zero, add_zero, le_refl]
    · have hcont : Continuous fun t : ℝ => w j (x + t • y) :=
        (w j).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
      have hlt : b j < w j x := lt_of_le_of_ne (hx j) (Ne.symm hj)
      exact ((isOpen_lt continuous_const hcont).eventually_mem (by simpa using hlt)).mono
        fun _ h => le_of_lt h
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp hclose
  have hpos : 0 < ε / 2 := by positivity
  have hplus := hp (x + (ε / 2) • y) (h (by rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; linarith))
  have hminus := hp (x + (-(ε / 2)) • y)
    (h (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hpos]; linarith))
  simp only [zero_sub, add_sub_cancel_left, inner_neg_left, real_inner_smul_right] at hplus hminus
  have he : ε / 2 * inner ℝ x y = 0 := by linarith
  exact (mul_eq_zero.mp he).resolve_left hpos.ne'

end Langlands.Analysis
