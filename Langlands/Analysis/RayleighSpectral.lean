import Langlands.Analysis.RayleighWordBound

/-! # Transfer of Rayleigh estimates across finite spectral expansions -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Analysis.RayleighSystem

open scoped RealInnerProductSpace

variable {ι V H W : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (D : RayleighSystem Unit ι V H)

/-- Every domain vector is a finite sum of eigenvectors of the sum of squares. -/
def HasEigenExpansion : Prop :=
  ∀ u, ∃ (s : Finset ℝ) (f : ℝ → V), u = ∑ r ∈ s, f r ∧ ∀ r, D.laplace () (f r) = r • f r

/-- Symmetry of the sum of squares with respect to the pairing given by `J`. -/
def LaplaceSymmetric (J : V →ₗ[ℝ] W) : Prop :=
  ∀ u v, ⟪J (D.laplace () u), J v⟫ = ⟪J u, J (D.laplace () v)⟫

theorem laplaceSymmetric_incl : D.LaplaceSymmetric D.incl := by
  intro u v
  simp only [laplace, LinearMap.sum_apply, LinearMap.comp_apply, map_sum,
    sum_inner, inner_sum, D.symm]

theorem laplace_pairing (u : V) :
    ⟪D.incl u, D.incl (D.laplace () u)⟫ = ∑ i, ‖D.incl (D.op i () u)‖ ^ 2 := by
  simp only [laplace, LinearMap.sum_apply, LinearMap.comp_apply, map_sum,
    inner_sum, ← real_inner_self_eq_norm_sq, D.symm]

theorem eigen_nonneg {r : ℝ} {u : V} (hu : ‖D.incl u‖ = 1) (hr : D.laplace () u = r • u) :
    0 ≤ r := by
  have h := D.laplace_pairing u
  rw [hr, map_smul, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at h
  exact h.symm ▸ Finset.sum_nonneg fun i _ => sq_nonneg _

variable {D} {J : V →ₗ[ℝ] W}

private theorem LaplaceSymmetric.split (h : D.LaplaceSymmetric J) (s : Finset ℝ)
    (f : ℝ → V) (hf : ∀ r, D.laplace () (f r) = r • f r) (a b : ℝ → ℝ) :
    ⟪J (∑ r ∈ s, a r • f r), J (∑ r ∈ s, b r • f r)⟫ =
      ∑ r ∈ s, a r * (b r * ‖J (f r)‖ ^ 2) := by
  rw [map_sum, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [inner_sum, Finset.sum_eq_single_of_mem r hr]
  · rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  · intro t _ ht
    have he := h (f r) (f t)
    rw [hf, hf, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right] at he
    have hz : ⟪J (f r), J (f t)⟫ = 0 := by
      apply (mul_eq_zero.mp (show (r - t) * ⟪J (f r), J (f t)⟫ = 0 by
        rw [sub_mul, he, sub_self])).resolve_left
      exact sub_ne_zero.mpr (Ne.symm ht)
    rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, hz, mul_zero, mul_zero]

private theorem LaplaceSymmetric.sum_norm_sq (h : D.LaplaceSymmetric J) (s : Finset ℝ)
    (f : ℝ → V) (hf : ∀ r, D.laplace () (f r) = r • f r) :
    ‖J (∑ r ∈ s, f r)‖ ^ 2 = ∑ r ∈ s, ‖J (f r)‖ ^ 2 := by
  simpa only [one_smul, one_mul, real_inner_self_eq_norm_sq] using
    h.split s f hf (fun _ => 1) (fun _ => 1)

/-- A lower estimate on a weighted sum of energy and test norm passes from
unit eigenvectors to all vectors. -/
theorem HasEigenExpansion.weighted (hd : D.HasEigenExpansion) (hs : D.LaplaceSymmetric J)
    (hi : Function.Injective D.incl) {e a t : ℝ}
    (h : ∀ r u, ‖D.incl u‖ = 1 → D.laplace () u = r • u →
      1 ≤ e + a * (1 + r) + t * ‖J u‖ ^ 2) (u : V) :
    ‖D.incl u‖ ^ 2 ≤ (e + a) * ‖D.incl u‖ ^ 2 + a * (∑ i, ‖D.incl (D.op i () u)‖ ^ 2) +
      t * ‖J u‖ ^ 2 := by
  obtain ⟨s, f, rfl, hf⟩ := hd u
  have hsum := D.laplaceSymmetric_incl.split s f hf (fun _ => 1) id
  simp only [one_smul, one_mul, id_eq] at hsum
  rw [← D.laplace_pairing, map_sum (D.laplace ()), D.laplaceSymmetric_incl.sum_norm_sq s f hf,
    hs.sum_norm_sq s f hf]
  simp_rw [hf, hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases hz : D.incl (f r) = 0
  · have hzero := hi (hz.trans (map_zero D.incl).symm)
    simp [hzero]
  have hp := norm_pos_iff.mpr hz
  have hh := h r (‖D.incl (f r)‖⁻¹ • f r)
    (by rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne'])
    (by rw [map_smul, hf, smul_comm])
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), mul_pow, inv_pow] at hh
  rw [← div_eq_inv_mul, ← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ (pow_pos hp 2)] at hh
  linarith

/-- A polynomial lower estimate on unit eigenvectors bounds the inclusion
by the test applied after a power of one plus the sum of squares. -/
theorem HasEigenExpansion.power (hd : D.HasEigenExpansion) (hs : D.LaplaceSymmetric J)
    {m : ℕ} {b : ℝ} (h : ∀ r u, ‖D.incl u‖ = 1 → D.laplace () u = r • u →
      b ≤ (1 + r) ^ m * ‖J u‖ ^ 2) (u : V) :
    b * ‖D.incl u‖ ^ 2 ≤ ‖J (((1 + D.laplace ()) ^ m : Module.End ℝ V) u)‖ ^ 2 := by
  obtain ⟨s, f, rfl, hf⟩ := hd u
  have hpow (r : ℝ) : ((1 + D.laplace ()) ^ m : Module.End ℝ V) (f r) = (1 + r) ^ m • f r := by
    clear h
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, LinearMap.add_apply,
        Module.End.one_apply, hf, pow_succ, mul_smul, add_smul, one_smul]
  rw [D.laplaceSymmetric_incl.sum_norm_sq s f hf, Finset.mul_sum,
    map_sum ((1 + D.laplace ()) ^ m : Module.End ℝ V), ← real_inner_self_eq_norm_sq]
  simp_rw [hpow]
  rw [hs.split s f hf (fun r => (1 + r) ^ m) (fun r => (1 + r) ^ m)]
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases hz : D.incl (f r) = 0
  · rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, ← mul_assoc, ← sq]
    positivity
  have hp := norm_pos_iff.mpr hz
  have hu : ‖D.incl (‖D.incl (f r)‖⁻¹ • f r)‖ = 1 := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hr : D.laplace () (‖D.incl (f r)‖⁻¹ • f r) = r • ‖D.incl (f r)‖⁻¹ • f r := by
    rw [map_smul, hf, smul_comm]
  have hh := h r _ hu hr
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), mul_pow, inv_pow,
    ← div_eq_inv_mul, ← mul_div_assoc, le_div_iff₀ (pow_pos hp 2)] at hh
  have hr₀ := D.eigen_nonneg hu hr
  exact hh.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith)))

end Langlands.Analysis.RayleighSystem
