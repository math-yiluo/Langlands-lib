import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! # Estimates from a cotangent spanning family on a residue fibre -/

namespace Langlands.Endoscopy.Weighted.Facet.OriginFibre

open scoped NNReal

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {v : Valuation R ℝ≥0} {x y z : A →ₐ[R] R} {c : ℝ≥0}

private theorem exists_largest_difference [Algebra.FiniteType R A]
    (hv : ∀ r, v r ≤ 1) (y z : A →ₐ[R] R) :
    ∃ b, ∀ a, v (y a - z a) ≤ v (y b - z b) := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := A)
  obtain ⟨b, _, hb⟩ := (insert 0 s).exists_max_image (fun a => v (y a - z a))
    (Finset.insert_nonempty _ _)
  refine ⟨b, fun a => ?_⟩
  have ha : a ∈ Algebra.adjoin R (s : Set A) := by rw [hs]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact hb a (Finset.mem_insert_of_mem ha)
  | algebraMap r => simp
  | add a b _ _ ha hb =>
    rw [map_add y, map_add z, add_sub_add_comm]
    exact v.map_add_le ha hb
  | mul a b _ _ ha hb =>
    rw [map_mul y, map_mul z,
      show y a * y b - z a * z b = y a * (y b - z b) + (y a - z a) * z b by ring]
    apply v.map_add_le
    · rw [map_mul]
      exact (mul_le_of_le_one_left bot_le (hv _)).trans hb
    · rw [map_mul]
      exact (mul_le_of_le_one_right bot_le (hv _)).trans ha

private theorem square_difference_lt
    (hy : ∀ a, v (y a - x a) < 1) (hz : ∀ a, v (z a - x a) < 1)
    (hc : 0 < c) (h : ∀ a, v (y a - z a) ≤ c)
    {a : A} (ha : a ∈ RingHom.ker x.toRingHom ^ 2) :
    v (y a - z a) < c := by
  rw [pow_two] at ha
  refine Submodule.mul_induction_on (C := fun b => v (y b - z b) < c) ha ?_ ?_
  · intro a ha b hb
    have hxa : x a = 0 := RingHom.mem_ker.mp ha
    have hxb : x b = 0 := RingHom.mem_ker.mp hb
    have hya : v (y a) < 1 := by simpa only [hxa, sub_zero] using hy a
    have hzb : v (z b) < 1 := by simpa only [hxb, sub_zero] using hz b
    rw [map_mul y, map_mul z,
      show y a * y b - z a * z b = y a * (y b - z b) + (y a - z a) * z b by ring]
    apply v.map_add_lt
    · rw [map_mul]
      exact (mul_le_mul_of_nonneg_left (h b) bot_le).trans_lt (mul_lt_of_lt_one_left hc hya)
    · rw [map_mul]
      exact (mul_le_mul_of_nonneg_right (h a) bot_le).trans_lt (mul_lt_of_lt_one_right hc hzb)
  · intro a b ha hb
    rw [map_add y, map_add z, add_sub_add_comm]
    exact v.map_add_lt ha hb

variable {n : ℕ} {f : Fin n → A}

/-- A linear expression modulo the square of the section ideal has strictly
smaller error on any two sections reducing to that section. -/
theorem parameter_error_lt
    (hy : ∀ a, v (y a - x a) < 1) (hz : ∀ a, v (z a - x a) < 1)
    (hc : 0 < c) (h : ∀ a, v (y a - z a) ≤ c)
    {a : A} {l : Fin n → R}
    (ha : a - algebraMap R A (x a) -
      ∑ i, algebraMap R A (l i) * (f i - algebraMap R A (x (f i))) ∈
        RingHom.ker x.toRingHom ^ 2) :
    v (y a - z a - ∑ i, l i * (y (f i) - z (f i))) < c := by
  have he := square_difference_lt hy hz hc h ha
  simp only [map_sub, map_sum, map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply] at he
  rw [sub_sub_sub_comm, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib] at he
  simpa only [← mul_sub, sub_sub_sub_cancel_right] using he

/-- Bounds on the chosen coordinates control every regular function on the
residue fibre, including when the bound is zero. -/
theorem parameter_bound [Algebra.FiniteType R A]
    (hv : ∀ r, v r ≤ 1)
    (hf : ∀ a : A, ∃ l : Fin n → R, a - algebraMap R A (x a) -
      ∑ i, algebraMap R A (l i) * (f i - algebraMap R A (x (f i))) ∈
        RingHom.ker x.toRingHom ^ 2)
    (hy : ∀ a, v (y a - x a) < 1) (hz : ∀ a, v (z a - x a) < 1)
    (h : ∀ i, v (y (f i) - z (f i)) ≤ c) :
    ∀ a, v (y a - z a) ≤ c := by
  obtain ⟨b, hb⟩ := exists_largest_difference hv y z
  suffices hbc : v (y b - z b) ≤ c from fun a => (hb a).trans hbc
  by_contra! hlt
  obtain ⟨l, hl⟩ := hf b
  have hpos : 0 < v (y b - z b) := bot_le.trans_lt hlt
  have he := parameter_error_lt hy hz hpos hb hl
  have hs : v (∑ i, l i * (y (f i) - z (f i))) ≤ c := by
    refine v.map_sum_le fun i _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left bot_le (hv _)).trans (h i)
  have hbad := v.map_add_lt he (hs.trans_lt hlt)
  rw [sub_add_cancel] at hbad
  exact lt_irrefl _ hbad

end Langlands.Endoscopy.Weighted.Facet.OriginFibre
