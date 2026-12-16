import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # A dyadic congruence subgroup of the hyperbolic unitary plane -/

namespace Langlands.Hecke.UnitaryCongruence

open IsUltrametricDist

variable {E H : Type*} [NontriviallyNormedField E] [IsUltrametricDist E] [Group H]

/-- Matrix coordinates for the hyperbolic unitary plane with the two arithmetic
bounds used in the dyadic congruence calculation. -/
structure Plane (E H : Type*) [NontriviallyNormedField E] [Group H] where
  σ : E ≃+* E
  iso : ∀ x, ‖σ x‖ = ‖x‖
  i : E
  skew : σ i = -i
  norm_i : ‖i‖ = 1
  two_pos : 0 < ‖(2 : E)‖
  two_lt : ‖(2 : E)‖ < 1
  unit_bound : ∀ x, ‖x‖ = 1 → ‖x * σ x - 1‖ ≤ ‖(2 : E)‖
  skew_bound : ∀ x, σ x = -x → ‖x‖ < 1 → ‖x‖ ^ 2 ≤ ‖(2 : E)‖
  M : H →* Matrix (Fin 2) (Fin 2) E
  inv : ∀ g, M g⁻¹ = !![σ (M g 1 1), σ (M g 0 1); σ (M g 1 0), σ (M g 0 0)]

namespace Plane

local notation "r" => ‖(2 : E)‖

variable (P : Plane E H) {x y z : E} {s t : ℝ}

theorem add_le (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) : ‖x + y‖ ≤ s :=
  (norm_add_le_max _ _).trans (max_le hx hy)

theorem sub_le (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) : ‖x - y‖ ≤ s := by
  rw [sub_eq_add_neg]
  exact add_le hx (by rwa [norm_neg])

omit [IsUltrametricDist E] in
theorem prod_le (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ t) : ‖x * y‖ ≤ s * t := by
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

omit [IsUltrametricDist E] in
theorem left_le (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ t) : ‖x * y‖ ≤ t := by
  simpa only [one_mul] using prod_le hx hy

omit [IsUltrametricDist E] in
theorem right_le (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ s := by
  simpa only [mul_one] using prod_le hx hy

omit [IsUltrametricDist E] in
theorem sq_le (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x * y‖ ≤ r ^ 2 := by
  rw [sq]
  exact prod_le hx hy

include P in
omit [IsUltrametricDist E] in
theorem two_sq_le : r ^ 2 ≤ r := by
  rw [sq]
  exact mul_le_of_le_one_right P.two_pos.le P.two_lt.le

include P in
theorem norm_eq_one (hx : ‖x - 1‖ ≤ r) : ‖x‖ = 1 := by
  have h : ‖x + -1‖ < max ‖x‖ ‖(-1 : E)‖ := by
    rw [← sub_eq_add_neg, norm_neg, norm_one]
    exact (hx.trans_lt P.two_lt).trans_le (le_max_right _ _)
  simpa only [norm_neg, norm_one] using norm_eq_of_add_norm_lt_max h

/-- Two cosets of the ball of radius |4|, specifying the off-diagonal entries. -/
def Root (x : E) : Prop := ‖x‖ ≤ r ^ 2 ∨ ‖x - 2 * P.i‖ ≤ r ^ 2

variable {P}

theorem Root.bound (hx : P.Root x) : ‖x‖ ≤ r := by
  rcases hx with h | h
  · exact h.trans P.two_sq_le
  · have hi : ‖2 * P.i‖ ≤ r := by rw [norm_mul, P.norm_i, mul_one]
    simpa only [sub_add_cancel] using add_le (h.trans P.two_sq_le) hi

theorem Root.error (hx : P.Root x) (hy : ‖y‖ ≤ r ^ 2) : P.Root (x + y) := by
  rcases hx with h | h
  · exact .inl (add_le h hy)
  · exact .inr (by rw [add_sub_right_comm]; exact add_le h hy)

theorem Root.add (hx : P.Root x) (hy : P.Root y) : P.Root (x + y) := by
  rcases hy with hy | hy
  · exact hx.error hy
  rcases hx with hx | hx
  · rw [add_comm]; exact Root.error (.inr hy) hx
  left
  rw [show x + y = (x - 2 * P.i) + (y - 2 * P.i) + 2 * (2 * P.i) by ring]
  exact add_le (add_le hx hy) (sq_le le_rfl (by rw [norm_mul, P.norm_i, mul_one]))

theorem Root.sigma (hx : P.Root x) : P.Root (P.σ x) := by
  rcases hx with h | h
  · exact .inl (by rwa [P.iso])
  right
  rw [show P.σ x - 2 * P.i = P.σ (x - 2 * P.i) - 2 * (2 * P.i) by
    rw [map_sub, map_mul, map_ofNat, P.skew]; ring]
  exact sub_le (by rwa [P.iso]) (sq_le le_rfl (by rw [norm_mul, P.norm_i, mul_one]))

theorem Root.scale (hx : P.Root x) (hy : ‖y - 1‖ ≤ r) : P.Root (y * x) := by
  rw [show y * x = x + (y - 1) * x by ring]
  exact hx.error (sq_le hy hx.bound)

theorem Root.div (hx : P.Root x) (hy : ‖y - 1‖ ≤ r) : P.Root (x / y) := by
  have h := P.norm_eq_one hy
  have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (h ▸ one_ne_zero)
  rw [div_eq_inv_mul]
  apply hx.scale
  rw [show y⁻¹ - 1 = (1 - y) / y by field_simp, norm_div, h, div_one, norm_sub_rev]
  exact hy

variable (P)

/-- The subgroup of integral matrices. -/
def integral : Subgroup H where
  carrier := {g | ∀ j k, ‖P.M g j k‖ ≤ 1}
  one_mem' := by
    intro j k
    simp only [map_one, Matrix.one_apply]
    split <;> simp
  mul_mem' {g h} hg hh := by
    intro j k
    rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact add_le (left_le (hg j _) (hh _ k)) (left_le (hg j _) (hh _ k))
  inv_mem' {g} hg := by
    intro j k
    rw [P.inv]
    fin_cases j <;> fin_cases k <;> simp [P.iso] <;> exact hg _ _

/-- At level two the matrix is scalar modulo four on the diagonal,
with off-diagonal entries in the specified pair of cosets. -/
structure Level (g : H) : Prop where
  a : ‖P.M g 0 0 - 1‖ ≤ r
  d : ‖P.M g 1 1 - 1‖ ≤ r
  diff : ‖P.M g 0 0 - P.M g 1 1‖ ≤ r ^ 2
  b : P.Root (P.M g 0 1)
  c : P.Root (P.M g 1 0)

variable {P} {g h : H}

theorem Level.integral (hg : P.Level g) : g ∈ P.integral := by
  intro j k
  fin_cases j <;> fin_cases k
  · exact (P.norm_eq_one hg.a).le
  · exact hg.b.bound.trans P.two_lt.le
  · exact hg.c.bound.trans P.two_lt.le
  · exact (P.norm_eq_one hg.d).le

theorem Level.mul (hg : P.Level g) (hh : P.Level h) : P.Level (g * h) := by
  have expand (u v : E) : u * v - 1 = u * (v - 1) + (u - 1) := by ring
  have gi : ∀ j k, ‖P.M g j k‖ ≤ 1 := hg.integral
  have hi : ∀ j k, ‖P.M h j k‖ ≤ 1 := hh.integral
  constructor <;> rw [map_mul] <;> simp only [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [add_sub_right_comm, expand]
    exact add_le (add_le (left_le (gi _ _) hh.a) hg.a)
      ((sq_le hg.b.bound hh.c.bound).trans P.two_sq_le)
  · rw [add_sub_assoc, expand]
    exact add_le ((sq_le hg.c.bound hh.b.bound).trans P.two_sq_le)
      (add_le (left_le (gi _ _) hh.d) hg.d)
  · rw [show P.M g 0 0 * P.M h 0 0 + P.M g 0 1 * P.M h 1 0 -
        (P.M g 1 0 * P.M h 0 1 + P.M g 1 1 * P.M h 1 1) =
        (P.M g 0 0 - P.M g 1 1) * P.M h 0 0 + P.M g 1 1 * (P.M h 0 0 - P.M h 1 1) +
        (P.M g 0 1 * P.M h 1 0 - P.M g 1 0 * P.M h 0 1) by ring]
    exact add_le (add_le (right_le hg.diff (hi _ _)) (left_le (gi _ _) hh.diff))
      (sub_le (sq_le hg.b.bound hh.c.bound) (sq_le hg.c.bound hh.b.bound))
  · rw [mul_comm (P.M g 0 1)]
    exact (hh.b.scale hg.a).add (hg.b.scale hh.d)
  · rw [mul_comm (P.M g 1 0)]
    exact (hg.c.scale hh.a).add (hh.c.scale hg.d)

theorem Level.inv (hg : P.Level g) : P.Level g⁻¹ := by
  constructor <;> rw [P.inv] <;> simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · simpa only [map_sub, map_one] using
      (show ‖P.σ (P.M g 1 1 - 1)‖ ≤ r by rw [P.iso]; exact hg.d)
  · simpa only [map_sub, map_one] using
      (show ‖P.σ (P.M g 0 0 - 1)‖ ≤ r by rw [P.iso]; exact hg.a)
  · rw [← map_sub, P.iso, norm_sub_rev]; exact hg.diff
  · exact hg.b.sigma
  · exact hg.c.sigma

variable (P)

/-- The two-coset congruence subgroup. -/
def level : Subgroup H where
  carrier := {g | P.Level g}
  one_mem' := by
    constructor <;> simp [Root]
  mul_mem' := Level.mul
  inv_mem' := Level.inv

theorem level_le_integral : P.level ≤ P.integral := fun _ h => Level.integral h

section Algebra
omit [IsUltrametricDist E]
theorem mul_inv (g : H) :
    P.M g * !![P.σ (P.M g 1 1), P.σ (P.M g 0 1); P.σ (P.M g 1 0), P.σ (P.M g 0 0)] = 1 := by
  rw [← P.inv, ← map_mul, mul_inv_cancel, map_one]

theorem inv_mul (g : H) :
    !![P.σ (P.M g 1 1), P.σ (P.M g 0 1); P.σ (P.M g 1 0), P.σ (P.M g 0 0)] * P.M g = 1 := by
  rw [← P.inv, ← map_mul, inv_mul_cancel, map_one]

theorem skew_ratio (h : x * P.σ y + y * P.σ x = 0) : P.σ (x / y) = -(x / y) := by
  by_cases hy : y = 0
  · simp [hy]
  rw [map_div₀]
  have hs : P.σ y ≠ 0 := by simpa using hy
  field_simp
  linear_combination h

/-- Each row of an integral unitary matrix has a unit, and the other entry
is a skew multiple of it. This rules out intermediate norms in the row. -/
theorem coefficient (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h : x * P.σ y + y * P.σ x = 0) (hu : 1 ≤ max ‖x‖ ‖y‖) :
    ‖x * P.σ x - 1‖ ≤ r ∨ ‖x * P.σ x‖ ≤ r := by
  rcases hx.eq_or_lt with hx | hx
  · exact .inl (P.unit_bound _ hx)
  have hny : ‖y‖ = 1 := hy.antisymm ((le_max_iff.mp hu).resolve_left hx.not_ge)
  right
  rw [norm_mul, P.iso, ← sq]
  simpa only [norm_div, hny, div_one] using
    P.skew_bound _ (P.skew_ratio h) (by rw [norm_div, hny, div_one]; exact hx)

end Algebra

theorem root_coeff (hx : P.Root x) (hy : ‖y - 1‖ ≤ r ∨ ‖y‖ ≤ r) : P.Root (y * x) :=
  hy.elim hx.scale fun h => .inl (sq_le h hx.bound)

private theorem row_max {a b c d : E} (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (h : a * c + b * d = 1) : 1 ≤ max ‖a‖ ‖b‖ := by
  have hab := add_le (right_le (le_max_left ‖a‖ ‖b‖) hc)
    (right_le (le_max_right ‖a‖ ‖b‖) hd)
  rwa [h, norm_one] at hab

private theorem offdiag {a b A B C D : E}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hu : 1 ≤ max ‖a‖ ‖b‖)
    (hab : a * P.σ b + b * P.σ a = 0)
    (hd : ‖A - D‖ ≤ r ^ 2) (hB : P.Root B) (hC : P.Root C) :
    P.Root ((a * A + b * C) * P.σ b + (a * B + b * D) * P.σ a) := by
  have h₁ := P.root_coeff hB (P.coefficient ha hb hab hu)
  have h₂ := P.root_coeff hC (P.coefficient hb ha ((add_comm _ _).trans hab)
    (by rwa [max_comm]))
  rw [show (a * A + b * C) * P.σ b + (a * B + b * D) * P.σ a =
      a * P.σ a * B + b * P.σ b * C + a * P.σ b * (A - D) by linear_combination D * hab]
  exact (h₁.add h₂).error (left_le (left_le ha (by rwa [P.iso])) hd)

/-- Conjugation by the full integral subgroup preserves the level condition. -/
theorem conj_mem (hg : g ∈ P.integral) (hh : h ∈ P.level) : g * h * g⁻¹ ∈ P.level := by
  change P.Level h at hh
  change ∀ j k, ‖P.M g j k‖ ≤ 1 at hg
  have hs (j k) : ‖P.σ (P.M g j k)‖ ≤ 1 := by rw [P.iso]; exact hg _ _
  have hp (j k l m) := left_le (hg j k) (hs l m)
  have h00 := congrArg (fun m => m 0 0) (P.mul_inv g)
  have h11 := congrArg (fun m => m 1 1) (P.mul_inv g)
  have h01 := congrArg (fun m => m 0 1) (P.mul_inv g)
  have h10 := congrArg (fun m => m 1 0) (P.mul_inv g)
  have e01 := congrArg (fun m => m 0 1) (P.inv_mul g)
  have e10 := congrArg (fun m => m 1 0) (P.inv_mul g)
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h11 h01 h10 e01 e10
  have ha := left_le (hp 0 0 1 1) hh.diff
  have hd := left_le (hp 1 0 0 1) hh.diff
  have hb := left_le (hp 0 0 1 0) hh.b.bound
  have hc := left_le (hp 0 1 1 1) hh.c.bound
  let s := P.M g 0 0 * P.σ (P.M g 1 0) * P.M h 0 1 +
    P.M g 0 1 * P.σ (P.M g 1 1) * P.M h 1 0
  have hsmall : ‖s‖ ≤ r := add_le hb hc
  have hA : P.M (g * h * g⁻¹) 0 0 = P.M h 1 1 + s +
      P.M g 0 0 * P.σ (P.M g 1 1) * (P.M h 0 0 - P.M h 1 1) := by
    rw [map_mul, map_mul, P.inv]
    simp [s, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination P.M h 1 1 * h00
  have hD : P.M (g * h * g⁻¹) 1 1 = P.M h 1 1 - s +
      P.M g 1 0 * P.σ (P.M g 0 1) * (P.M h 0 0 - P.M h 1 1) := by
    rw [map_mul, map_mul, P.inv]
    simp [s, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination P.M h 1 1 * h11 + P.M h 0 1 * e10 + P.M h 1 0 * e01
  change P.Level _
  constructor
  · rw [hA, add_sub_right_comm, add_sub_right_comm]
    exact add_le (add_le hh.d hsmall) (ha.trans P.two_sq_le)
  · rw [hD, add_sub_right_comm, sub_right_comm]
    exact add_le (sub_le hh.d hsmall) (hd.trans P.two_sq_le)
  · rw [hA, hD, add_sub_add_comm, show P.M h 1 1 + s - (P.M h 1 1 - s) = 2 * s by ring]
    exact add_le (sq_le le_rfl hsmall) (sub_le ha hd)
  · rw [map_mul, map_mul, P.inv]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact P.offdiag (hg _ _) (hg _ _) (row_max (hs _ _) (hs _ _) h00) h01 hh.diff hh.b hh.c
  · rw [map_mul, map_mul, P.inv]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact P.offdiag (hg _ _) (hg _ _) (row_max (hs _ _) (hs _ _) h11) h10 hh.diff hh.b hh.c

end Plane
end Langlands.Hecke.UnitaryCongruence
