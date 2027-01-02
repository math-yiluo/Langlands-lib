import Mathlib.Data.Set.Card
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Tauto

/-! # Normalized products along galleries with one repeated wall -/

noncomputable section

namespace Langlands.Hecke.SphericalTranslation

variable {W : Type*} [Group W]

/-- Separating reflections between pairs of chambers indexed by a group.
Every nonidentity element admits a first step along a separating wall. -/
structure Gallery (W : Type*) [Group W] where
  cross : W → W → Set W
  finite : ∀ x y, (cross x y).Finite
  left : ∀ g x y r, r ∈ cross (g * x) (g * y) ↔ g⁻¹ * r * g ∈ cross x y
  toggle : ∀ x y z r, r ∈ cross x z ↔ (r ∈ cross x y ↔ r ∉ cross y z)
  step : ∀ y, y ≠ 1 → ∃ s ∈ cross 1 y, s * s = 1 ∧ cross 1 s = {s}

namespace Gallery

variable (P : Gallery W)

def Simple (s : W) : Prop := s * s = 1 ∧ P.cross 1 s = {s}

def len (x : W) := (P.cross 1 x).ncard

@[simp] theorem cross_self (x : W) : P.cross x x = ∅ := by
  ext r
  have := P.toggle x x x r
  simp only [Set.notMem_empty, iff_false]
  tauto

@[simp] theorem len_one : P.len 1 = 0 := by simp [len]

theorem ncard_cross (x y : W) : (P.cross x (x * y)).ncard = P.len y := by
  have eq : P.cross x (x * y) = (MulAut.conj x) '' P.cross 1 y := by
    ext r
    have h := P.left x 1 y r
    rw [mul_one] at h
    rw [h, Set.mem_image]
    constructor
    · exact fun hr => ⟨_, hr, by rw [MulAut.conj_apply]; group⟩
    · rintro ⟨t, ht, rfl⟩
      rwa [MulAut.conj_apply, mul_assoc x t, inv_mul_cancel_left, inv_mul_cancel_right]
  rw [eq, Set.ncard_image_of_injective _ (MulAut.conj x).injective]
  rfl

theorem cross_comm (x y : W) : P.cross x y = P.cross y x := by
  ext r
  have h := P.toggle x y x r
  rw [P.cross_self] at h
  simp only [Set.notMem_empty] at h
  tauto

theorem len_inv (x : W) : P.len x⁻¹ = P.len x := by
  rw [← P.ncard_cross x x⁻¹, mul_inv_cancel, P.cross_comm]
  rfl

theorem count (x y : W) : P.len (x * y) +
    2 * (P.cross 1 x ∩ P.cross x (x * y)).ncard = P.len x + P.len y := by
  have he : P.cross 1 (x * y) = (P.cross 1 x ∪ P.cross x (x * y)) \
      (P.cross 1 x ∩ P.cross x (x * y)) := by
    ext r
    rw [P.toggle 1 x (x * y), Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
    tauto
  have h := Set.ncard_union_add_ncard_inter _ _ (P.finite 1 x) (P.finite x (x * y))
  have h' := Set.ncard_sdiff_add_ncard_of_subset
    (Set.inter_subset_left.trans Set.subset_union_left : P.cross 1 x ∩ P.cross x (x * y) ⊆
      P.cross 1 x ∪ P.cross x (x * y)) ((P.finite 1 x).union (P.finite x (x * y)))
  rw [← he] at h'
  rw [P.ncard_cross] at h
  unfold len at *
  omega

theorem additive_iff (x y : W) : P.len (x * y) = P.len x + P.len y ↔
    Disjoint (P.cross 1 x) (P.cross x (x * y)) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.ncard_eq_zero ((P.finite 1 x).inter_of_left _)]
  have := P.count x y
  omega

theorem subadditive (x y : W) : P.len (x * y) ≤ P.len x + P.len y := by
  have := P.count x y
  omega

theorem simple_len {s : W} (hs : P.Simple s) : P.len s = 1 := by
  rw [len, hs.2, Set.ncard_singleton]

theorem simple_cross {s : W} (hs : P.Simple s) (x : W) :
    P.cross x (x * s) = {x * s * x⁻¹} := by
  ext r
  have h := P.left x 1 s r
  rw [mul_one, hs.2, Set.mem_singleton_iff] at h
  rw [h, Set.mem_singleton_iff, mul_assoc, inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq]

theorem simple_step {s : W} (hs : P.Simple s) (x : W) :
    (P.len (x * s) = P.len x + 1 ∧ P.cross 1 x ⊆ P.cross 1 (x * s)) ∨
    (P.len (x * s) + 1 = P.len x ∧ P.cross 1 x ⊆ insert (x * s * x⁻¹) (P.cross 1 (x * s))) := by
  have hc := P.count x s
  rw [P.simple_len hs, P.simple_cross hs] at hc
  by_cases h : x * s * x⁻¹ ∈ P.cross 1 x
  · right
    rw [Set.inter_singleton_of_mem h, Set.ncard_singleton] at hc
    refine ⟨by omega, fun r hr => ?_⟩
    rw [Set.mem_insert_iff, P.toggle 1 x (x * s), P.simple_cross hs,
      Set.mem_singleton_iff]
    tauto
  · left
    rw [Set.inter_singleton_eq_empty.mpr h, Set.ncard_empty] at hc
    refine ⟨by omega, fun r hr => ?_⟩
    rw [P.toggle 1 x (x * s), P.simple_cross hs, Set.mem_singleton_iff]
    exact iff_of_true hr (fun e => h (e ▸ hr))

theorem factor (y : W) (hy : y ≠ 1) :
    ∃ s t : W, P.Simple s ∧ y = s * t ∧ P.len y = P.len t + 1 := by
  obtain ⟨s, hs, hs2, he⟩ := P.step y hy
  have hst : s * (s * y) = y := by rw [← mul_assoc, hs2, one_mul]
  refine ⟨s, s * y, ⟨hs2, he⟩, hst.symm, ?_⟩
  have hadd : Disjoint (P.cross 1 s) (P.cross s (s * (s * y))) := by
    rw [hst, he, Set.disjoint_singleton_left]
    exact (P.toggle 1 s y s).mp hs |>.mp (by rw [he]; exact Set.mem_singleton _)
  have := (P.additive_iff _ _).mpr hadd
  rwa [hst, P.simple_len ⟨hs2, he⟩, add_comm] at this

end Gallery

variable {A : Type*} [Ring A] [Algebra ℂ A] {P : Gallery W}

/-- The equal-parameter relations needed for a single repeated wall. -/
structure Rules (P : Gallery W) (N : W → A) (c : ℂ) : Prop where
  one : N 1 = 1
  quadratic : ∀ s, P.Simple s → N s * N s = 1 + c • N s
  ascend : ∀ x s, P.Simple s → P.len (x * s) = P.len x + 1 → N x * N s = N (x * s)

namespace Rules

variable {N : W → A} {c : ℂ} (H : Rules P N c)

include H

theorem mul_of_add {x y : W} (h : P.len (x * y) = P.len x + P.len y) :
    N x * N y = N (x * y) := by
  by_cases hy : y = 1
  · rw [hy, H.one, mul_one, mul_one]
  obtain ⟨s, t, hs, ht, he⟩ := P.factor y⁻¹ (inv_ne_one.mpr hy)
  have heq : y = t⁻¹ * s := by
    have hi : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs.1
    rw [← inv_inv y, ht, mul_inv_rev, hi]
  rw [P.len_inv, heq, ← P.len_inv t] at he
  rw [heq] at h ⊢
  rw [← mul_assoc] at h ⊢
  have h₁ := P.subadditive x t⁻¹
  have h₂ := P.subadditive (x * t⁻¹) s
  rw [P.simple_len hs] at h₂
  have hx : P.len (x * t⁻¹) = P.len x + P.len t⁻¹ := by omega
  rw [← H.ascend _ _ hs he, ← mul_assoc, mul_of_add hx]
  exact H.ascend _ _ hs (by omega)
termination_by P.len y
decreasing_by
  rw [P.len_inv] at he
  rw [P.len_inv]
  omega

theorem simple_inverse {s : W} (hs : P.Simple s) :
    N s * (N s - c • (1 : A)) = 1 ∧ (N s - c • (1 : A)) * N s = 1 := by
  rw [mul_sub, sub_mul, H.quadratic _ hs, mul_smul_comm, smul_mul_assoc, one_mul, mul_one,
    add_sub_cancel_right]
  exact ⟨rfl, rfl⟩

theorem unit (x : W) : IsUnit (N x) := by
  by_cases hx : x = 1
  · rw [hx, H.one]
    exact isUnit_one
  obtain ⟨s, t, hs, rfl, he⟩ := P.factor x hx
  have hu : IsUnit (N s) :=
    ⟨⟨N s, N s - c • (1 : A), (H.simple_inverse hs).1, (H.simple_inverse hs).2⟩, rfl⟩
  rw [← H.mul_of_add (show P.len (s * t) = P.len s + P.len t by
    rw [he, P.simple_len hs, add_comm])]
  exact hu.mul (unit t)
termination_by P.len x
decreasing_by omega

theorem descend {x s : W} (hs : P.Simple s) (h : P.len (x * s) + 1 = P.len x) :
    N x * N s = N (x * s) + c • N x := by
  have he : N (x * s) * N s = N x := by
    rw [H.ascend _ _ hs (by rw [mul_assoc, hs.1, mul_one, h]), mul_assoc, hs.1, mul_one]
  calc
    N x * N s = N (x * s) * (N s * N s) := by rw [← mul_assoc, he]
    _ = _ := by rw [H.quadratic _ hs, mul_add, mul_one, mul_smul_comm, he]

/-- With a unique repeated wall and the expected length after folding, the
product has precisely the unfolded and folded terms. -/
theorem fold {x y r : W} (hr : r ∈ P.cross 1 x) (hr' : r ∉ P.cross 1 (x * y))
    (h : P.len (x * y) + 2 = P.len x + P.len y)
    (hf : P.len (r * (x * y)) + 1 = P.len x + P.len y) :
    N x * N y = N (x * y) + c • N (r * (x * y)) := by
  have hy : y ≠ 1 := by rintro rfl; rw [mul_one] at hr'; contradiction
  obtain ⟨s, t, hs, rfl, he⟩ := P.factor y hy
  rw [← mul_assoc x s t] at hr' h hf ⊢
  rw [← H.mul_of_add (show P.len (s * t) = P.len s + P.len t by
    rw [he, P.simple_len hs, add_comm]), ← mul_assoc]
  rcases P.simple_step hs x with ⟨h₁, sub⟩ | ⟨h₁, sub⟩
  · rw [H.ascend x s hs h₁]
    exact fold (sub hr) hr' (by omega) (by omega)
  · have ha : P.len (x * s * t) = P.len (x * s) + P.len t := by omega
    have heq : r = x * s * x⁻¹ := by
      rcases sub hr with h | h
      · exact h
      · have hn := Set.disjoint_left.mp ((P.additive_iff _ _).mp ha) h
        exact (hr' ((P.toggle 1 (x * s) _ _).mpr (iff_of_true h hn))).elim
    have hf' : r * (x * s * t) = x * t := by
      rw [heq, mul_assoc, mul_assoc x s t, inv_mul_cancel_left,
        ← mul_assoc, mul_assoc x s s, hs.1, mul_one]
    rw [hf'] at hf ⊢
    rw [H.descend hs h₁, add_mul, smul_mul_assoc, H.mul_of_add ha,
      H.mul_of_add (show P.len (x * t) = P.len x + P.len t by omega)]
termination_by P.len y
decreasing_by omega

/-- The wall identity for the inverse of a simple generator. Here `w` has
one descent at the join of the two copies, the wall `r`. -/
theorem wall {t b s w r : W} (hs : P.Simple s)
    (ht : w * s = t) (htl : P.len t = P.len w + 1)
    (hww : w * w = b * b) (hrw : r * (w * w) = b * w)
    (hbb : P.len (b * b) = P.len b + P.len b)
    (hbw : P.len (b * w) = P.len b + P.len w)
    (hover : P.cross 1 w ∩ P.cross w (w * w) = {r}) :
    let S := N s - c • (1 : A)
    N t * S * N t = N b ^ 2 * S + c • (N b ^ 2 + N b * N t) := by
  intro S
  have htw : N w * N s = N t := (H.ascend w s hs (by rwa [ht])).trans (congrArg N ht)
  have hsw : N t * S = N w := by rw [← htw, mul_assoc, (H.simple_inverse hs).1, mul_one]
  have hcount := P.count w w
  rw [hover, Set.ncard_singleton] at hcount
  have hr : r ∈ P.cross 1 w ∩ P.cross w (w * w) := by rw [hover]; exact Set.mem_singleton _
  have hr' : r ∉ P.cross 1 (w * w) := fun h => ((P.toggle 1 w _ _).mp h).mp hr.1 hr.2
  have hlen : P.len (r * (w * w)) + 1 = P.len w + P.len w := by
    rw [hrw, hbw]
    rw [hww, hbb] at hcount
    omega
  have he := H.fold hr.1 hr' hcount hlen
  rw [hrw, hww, ← H.mul_of_add hbb, ← H.mul_of_add hbw] at he
  calc
    N t * S * N t = N w * N w * N s := by rw [hsw, mul_assoc, htw]
    _ = N b ^ 2 * N s + c • (N b * N t) := by
      rw [he, add_mul, smul_mul_assoc, mul_assoc (N b) (N w), htw, sq]
    _ = _ := by
      dsimp only [S]
      rw [mul_sub, mul_smul_comm, mul_one, smul_add, ← add_assoc, sub_add_cancel]

end Rules

end Langlands.Hecke.SphericalTranslation
