import Langlands.Geometry.Metric.KPGeodesicUniquenessProof
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Field.Periodic

/-! # Distance under a shared apartment translation -/

open scoped TensorProduct

namespace Langlands.Geometry.Metric.KP

variable {X : Type*} [MetricSpace X]

private theorem isNPCMidpoint_of_half_dist (hX : IsNonpositivelyCurved X) {x y m : X}
    (hx : dist x m = dist x y / 2) (hy : dist m y = dist x y / 2) :
    IsNPCMidpoint x y m := by
  obtain ⟨p, hp⟩ := hX x y
  have hmp : m = p := eq_of_dist_eq_of_dist_add_eq hX (hx.trans hp.dist_left.symm)
    (hy.trans ((dist_comm p y).trans hp.dist_right).symm) (by linarith)
  exact hmp ▸ hp

private theorem dist_midpoints_le_half_of_common_endpoint {x y z p q : X}
    (hp : IsNPCMidpoint x y p) (hq : IsNPCMidpoint x z q) :
    dist p q ≤ dist y z / 2 := by
  have h₁ := hp q
  have h₂ := hq y
  rw [hq.dist_left, dist_comm y q] at h₁
  rw [dist_comm z y] at h₂
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  nlinarith only [h₁, h₂]

private theorem dist_midpoints_le (hX : IsNonpositivelyCurved X) {x₀ x₁ y₀ y₁ p q : X}
    (hp : IsNPCMidpoint x₀ x₁ p) (hq : IsNPCMidpoint y₀ y₁ q) :
    dist p q ≤ (dist x₀ y₀ + dist x₁ y₁) / 2 := by
  obtain ⟨m, hm⟩ := hX x₀ y₁
  have hm' : IsNPCMidpoint y₁ x₀ m := by
    intro z
    simpa only [dist_comm y₁ x₀, add_comm (dist y₁ z ^ 2)] using hm z
  have hq' : IsNPCMidpoint y₁ y₀ q := by
    intro z
    simpa only [dist_comm y₁ y₀, add_comm (dist y₁ z ^ 2)] using hq z
  linarith [dist_triangle p m q, dist_midpoints_le_half_of_common_endpoint hp hm,
    dist_midpoints_le_half_of_common_endpoint hm' hq']

private theorem isNPCMidpoint_of_line (hX : IsNonpositivelyCurved X) {p : ℝ → X} {d : ℝ}
    (hp : ∀ r s, dist (p r) (p s) = |r - s| * d) (r s : ℝ) :
    IsNPCMidpoint (p r) (p s) (p ((r + s) / 2)) := by
  apply isNPCMidpoint_of_half_dist hX <;> simp only [hp]
  · rw [show r - (r + s) / 2 = (r - s) / 2 by ring, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  · rw [show (r + s) / 2 - s = (r - s) / 2 by ring, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring

/-- The distance between two constant-speed lines with periodic mutual distance is constant. -/
private theorem dist_eq_of_periodic_lines (hX : IsNonpositivelyCurved X) {p q : ℝ → X} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : ∀ r s, dist (p r) (p s) = |r - s| * a)
    (hq : ∀ r s, dist (q r) (q s) = |r - s| * b)
    (hperiod : Function.Periodic (fun r => dist (p r) (q r)) 1) (r : ℝ) :
    dist (p r) (q r) = dist (p 0) (q 0) := by
  let d : ℝ → ℝ := fun r => dist (p r) (q r)
  have hmid (s t : ℝ) : d ((s + t) / 2) ≤ (d s + d t) / 2 :=
    dist_midpoints_le hX (isNPCMidpoint_of_line hX hp s t) (isNPCMidpoint_of_line hX hq s t)
  have hbound (s : ℝ) : d s ≤ d 0 + (a + b) := by
    let t := s - (⌊s⌋ : ℝ)
    have ht₀ : 0 ≤ t := sub_nonneg.mpr (Int.floor_le s)
    have ht₁ : t ≤ 1 := (Int.fract_lt_one s).le
    have hst : d t = d s := by
      simpa only [mul_one] using hperiod.sub_int_mul_eq (x := s) ⌊s⌋
    have hp' : dist (p t) (p 0) ≤ a := by
      rw [hp, sub_zero, abs_of_nonneg ht₀]
      exact mul_le_of_le_one_left ha ht₁
    have hq' : dist (q 0) (q t) ≤ b := by
      rw [dist_comm, hq, sub_zero, abs_of_nonneg ht₀]
      exact mul_le_of_le_one_left hb ht₁
    have hh := dist_triangle (p t) (p 0) (q t)
    have hj := dist_triangle (p 0) (q 0) (q t)
    change d t ≤ _ at hh
    rw [hst] at hh
    change dist (p 0) (q t) ≤ d 0 + _ at hj
    linarith
  have hle (s : ℝ) : d s ≤ d 0 := by
    by_contra! hs
    have hgrowth (n : ℕ) : (2 : ℝ) ^ n * (d s - d 0) ≤ d (2 ^ n * s) - d 0 := by
      induction n with
      | zero => simp
      | succ n ih =>
        have h := hmid 0 (2 ^ (n + 1) * s)
        rw [show (0 + (2 : ℝ) ^ (n + 1) * s) / 2 = 2 ^ n * s by rw [pow_succ]; ring] at h
        rw [pow_succ] at h ⊢
        linarith
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((a + b) / (d s - d 0))
      (by norm_num : (1 : ℝ) < 2)
    have hlt : a + b < (2 : ℝ) ^ n * (d s - d 0) := (div_lt_iff₀ (sub_pos.mpr hs)).mp hn
    linarith [hgrowth n, hbound (2 ^ n * s)]
  have h := hmid r (-r)
  rw [add_neg_cancel, zero_div] at h
  exact le_antisymm (hle r) (by linarith [hle (-r)])

/-- Constant-speed affine lines and simultaneous lattice periods give equality of distances
at every real cocharacter translate. -/
theorem dist_eq_of_lattice_translation {Λ : Type*} [AddCommGroup Λ]
    (hX : IsNonpositivelyCurved X) (p q : (ℝ ⊗[ℤ] Λ) → X)
    (hp : ∀ v c, ∃ a ≥ 0, ∀ r s,
      dist (p (v + r ⊗ₜ[ℤ] c)) (p (v + s ⊗ₜ[ℤ] c)) = |r - s| * a)
    (hq : ∀ v c, ∃ b ≥ 0, ∀ r s,
      dist (q (v + r ⊗ₜ[ℤ] c)) (q (v + s ⊗ₜ[ℤ] c)) = |r - s| * b)
    (hperiod : ∀ v c, dist (p (v + 1 ⊗ₜ[ℤ] c)) (q (v + 1 ⊗ₜ[ℤ] c)) = dist (p v) (q v))
    (w : ℝ ⊗[ℤ] Λ) : dist (p w) (q w) = dist (p 0) (q 0) := by
  suffices ∀ v, dist (p (v + w)) (q (v + w)) = dist (p v) (q v) by simpa using this 0
  induction w using TensorProduct.inductionOn with
  | tmul r c =>
    intro v
    obtain ⟨a, ha, hap⟩ := hp v c
    obtain ⟨b, hb, haq⟩ := hq v c
    have h := dist_eq_of_periodic_lines hX ha hb hap haq (fun s => by
      simpa only [TensorProduct.add_tmul, ← add_assoc] using hperiod (v + s ⊗ₜ[ℤ] c) c) r
    simpa only [TensorProduct.zero_tmul, add_zero] using h
  | add v w hv hw =>
    intro z
    rw [← add_assoc, hw, hv]

end Langlands.Geometry.Metric.KP
