import Langlands.Endoscopy.Generic.EvenShift
import Langlands.Endoscopy.Generic.EvenRegularRankProof
import Langlands.Endoscopy.Classical.EvenOrthogonalSource

/-! # Entries, powers and centralizer of the rational orthogonal shift -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open EvenOrthogonal
open scoped _root_.Matrix
universe v

namespace EvenShift
variable {F : Type} [Field F] {d : Fˣ} {m : ℕ}

-- The entry calculation of `EvenTraceProof` with the rational mirror permutation.
theorem mirror_mirror (i : Index m) : mirror (mirror i) = i := by
  rcases i with (_ | i) | (_ | i) <;> rfl

def wt (d : Fˣ) : Index m → F
  | .inl (some _) => 1
  | .inr (some _) => 1
  | .inl none => 2
  | .inr none => -2 * d.val

theorem wt_mirror (i : Index m) : wt d (mirror i) = wt d i := by
  rcases i with (_ | i) | (_ | i) <;> rfl

theorem wt_ne [CharZero F] (i : Index m) : wt d i ≠ 0 := by
  rcases i with (_ | i) | (_ | i) <;> simp [wt]

theorem gram_row (i j : Index m) : gram m d i j = if j = mirror i then wt d i else 0 := by
  change pairing m d _ _ = _
  rcases i with (_ | i) | (_ | i) <;> rcases j with (_ | j) | (_ | j) <;>
    simp [pairing, Pi.single_apply, wt, mirror, eq_comm]

theorem gram_col (i j : Index m) : gram m d i j = if i = mirror j then wt d j else 0 := by
  rw [gram_row]
  by_cases h : j = mirror i
  · subst j; simp [mirror_mirror, wt_mirror]
  · have h' : i ≠ mirror j := fun he => h (by rw [he, mirror_mirror])
    simp [h, h']

theorem mem (X : Matrix (Index m) (Index m) F) : X ∈ lieSpace m d ↔ ∀ i j,
    X i j * wt d i + wt d j * X (mirror j) (mirror i) = 0 := by
  have he (i j : Index m) : (Xᵀ * gram m d + gram m d * X) j (mirror i) =
      X i j * wt d i + wt d j * X (mirror j) (mirror i) := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      gram_col _ (mirror i), gram_row j, mirror_mirror, wt_mirror, mul_ite, ite_mul, zero_mul, mul_zero]
    simp
  change Xᵀ * gram m d + gram m d * X = 0 ↔ _
  constructor
  · intro h i j; rw [← he, h]; rfl
  · intro h
    ext j k
    simpa [mirror_mirror] using (he (mirror k) j).trans (h (mirror k) j)

def test (d : Fˣ) (i j : Index m) : Matrix (Index m) (Index m) F :=
  Matrix.single j i (wt d i) - Matrix.single (mirror i) (mirror j) (wt d j)

theorem test_mem (i j : Index m) : test d i j ∈ lieSpace m d := by
  rw [mem]
  intro k l
  have e (x y : Index m) : x = mirror y ↔ mirror x = y :=
    ⟨fun h => by rw [h, mirror_mirror], fun h => by rw [← h, mirror_mirror]⟩
  have e' (x y : Index m) : mirror x = mirror y ↔ x = y := Function.Involutive.injective mirror_mirror |>.eq_iff
  simp only [test, Matrix.sub_apply, Matrix.single_apply, e', e j l, e i k]
  simp only [show (mirror j = l ∧ mirror i = k) ↔ (mirror i = k ∧ mirror j = l) from and_comm,
    show (i = l ∧ j = k) ↔ (j = k ∧ i = l) from and_comm]
  split_ifs with h h' h'
  · rw [← h.1, ← h.2, show wt d j = wt d i by rw [h.1, ← h'.1, wt_mirror]]; ring
  · rw [← h.1, ← h.2]; ring
  · rw [← h'.1, ← h'.2, wt_mirror, wt_mirror]; ring
  · ring

theorem level_mirror (i : Index m) : level (mirror i) + level i = 2*m := by
  rcases i with (_ | i) | (_ | i) <;> simp only [level, mirror] <;> omega

theorem level_next (i : Fin m) : level (next i) = i.val + 1 := by
  unfold next
  split <;> simp only [level]
  omega

theorem level_le (i : Index m) : level i ≤ 2*m := by
  have := level_mirror i
  omega

theorem lower (F : Type) [Field F] (i j : Index m) (h : shift m F i j ≠ 0) :
    level i = level j + 1 := by
  contrapose! h
  rw [shift, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have ht : ¬(next k = i ∧ left k = j) := by
    rintro ⟨rfl, rfl⟩
    exact h (level_next k)
  have ht' : ¬(mirror (left k) = i ∧ mirror (next k) = j) := by
    rintro ⟨rfl, rfl⟩
    have h₁ := level_mirror (left k)
    have h₂ := level_mirror (next k)
    rw [level_next] at h₂
    change level (mirror (left k)) + k.val = 2*m at h₁
    omega
  simp [ht, ht']

private theorem power (F : Type) [Field F] (k : ℕ) (i j : Index m)
    (h : level i < k) : (shift m F ^ k) i j = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases he : shift m F i l = 0
    · rw [he, zero_mul]
    have := lower F i l he
    rw [ih l (by omega), mul_zero]

private theorem disjoint (i j : Fin m) : left i ≠ mirror (next j) := by
  unfold next
  split <;> simp [left, mirror]

private theorem left_col (F : Type) [Field F] (i : Fin m) (l : Index m) :
    shift m F l (left i) = if l = next i then 1 else 0 := by
  rw [shift, Matrix.sum_apply, Finset.sum_eq_single i]
  · simp [Matrix.single_apply, (disjoint i i).symm, eq_comm]
  · intro k _ hk
    have h : left k ≠ left i := by simpa [left] using hk
    simp [h, (disjoint i k).symm]
  · simp

private theorem right_col (F : Type) [Field F] (i : Fin m) (l : Index m) :
    shift m F l (mirror (next i)) =
      if l = mirror (left i) then -(if i.val + 1 < m then 1 else 2) else 0 := by
  rw [shift, Matrix.sum_apply, Finset.sum_eq_single i]
  · by_cases hl : l = mirror (left i) <;> simp [disjoint i i, hl, eq_comm]
  · intro k _ hk
    have h : mirror (next k) ≠ mirror (next i) := by
      intro he
      have he' := congrArg (level ∘ mirror) he
      simp only [Function.comp_apply, mirror_mirror, level_next] at he'
      exact hk (Fin.ext (by omega))
    simp [h, disjoint k i]
  · simp

private theorem predecessor (F : Type) [Field F] [CharZero F]
    (j : Index m) (hj : j ≠ .inr none) (hp : 0 < level j) :
    ∃ (k : Index m) (a : F), k ≠ .inr none ∧ level k + 1 = level j ∧ a ≠ 0 ∧
      ∀ l, shift m F l k = if l = j then a else 0 := by
  have e (i : Fin m) (hi : next i = j) :
      ∃ (k : Index m) (a : F), k ≠ .inr none ∧ level k + 1 = level j ∧ a ≠ 0 ∧
        ∀ l, shift m F l k = if l = j then a else 0 := by
    subst j
    exact ⟨left i, 1, by simp [left], (level_next i).symm, one_ne_zero, left_col F i⟩
  rcases j with (_ | i) | (_ | i)
  · change 0 < m at hp
    apply e ⟨m-1, by omega⟩
    simp [next, show ¬m-1+1 < m by omega]
  · change 0 < i.val at hp
    apply e ⟨i.val-1, by omega⟩
    simp [next, Nat.sub_add_cancel hp]
  · exact (hj rfl).elim
  · refine ⟨mirror (next i), _, ?_, ?_, ?_, right_col F i⟩
    · unfold next
      split <;> simp [mirror]
    · have h := level_mirror (next i)
      rw [level_next] at h
      change level (mirror (next i)) + 1 = 2*m - i.val
      omega
    · split <;> norm_num

private theorem column (F : Type) [Field F] [CharZero F] (j : Index m) (hj : j ≠ .inr none) :
    ∃ (k : Index m) (a : F), a ≠ 0 ∧
      ∀ l, (shift m F ^ level j) l k = if l = j then a else 0 := by
  by_cases h : level j = 0
  · exact ⟨j, 1, one_ne_zero, fun l => by rw [h, pow_zero, Matrix.one_apply]⟩
  obtain ⟨k, a, hk, he, ha, hc⟩ := predecessor F j hj (Nat.pos_of_ne_zero h)
  obtain ⟨u, b, hb, hu⟩ := column F k hk
  refine ⟨u, a*b, mul_ne_zero ha hb, fun l => ?_⟩
  rw [← he, pow_succ', Matrix.mul_apply]
  simp [hu, hc, ite_mul]
termination_by level j
decreasing_by omega

private theorem central [CharZero F] (z : lieSpace m d) (hz : Commute (shift m F) z.val)
    (i j : Index m) (hij : level i < level j) : z.val i j = 0 := by
  have step (s t : Index m) (h : level s < level t) (ht : t ≠ .inr none) :
      z.val s t = 0 := by
    obtain ⟨k, a, ha, hc⟩ := column F t ht
    have he := congrArg (fun M => M s k) (hz.pow_left (level t)).eq
    simp only [Matrix.mul_apply, power F _ _ _ h, zero_mul, Finset.sum_const_zero, hc,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at he
    exact (mul_eq_zero.mp he.symm).resolve_right ha
  by_cases hj : j = .inr none
  · have hr := level_mirror i
    have hs := level_mirror j
    have hi : mirror i ≠ .inr none := by
      intro he
      rw [he] at hr
      rw [hj] at hij
      simp only [level] at hr hij
      omega
    have he := (mem z.val).mp z.property i j
    rw [step _ _ (by omega) hi, mul_zero, add_zero] at he
    exact (mul_eq_zero.mp he).resolve_right (wt_ne i)
  exact step i j hij hj

private theorem test_sum (d : Fˣ) (m : ℕ) :
    shift m F = ∑ i : Fin m, test d (left i) (next i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold test next
  split <;> rfl

private theorem trace_shift [CharZero F] (z : lieSpace m d) :
    Matrix.trace (shift m F * z.val) = 2 * ∑ i : Fin m, z.val (left i) (next i) := by
  rw [test_sum d, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := (mem z.val).mp z.property (left i) (next i)
  rw [test, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_single_mul, Matrix.trace_single_mul,
    smul_eq_mul, smul_eq_mul]
  rw [show wt d (left i) = 1 from rfl] at he ⊢
  linear_combination -he

variable {K : Type v} [Field K]

private theorem mul_entry (A : Matrix (Index m) (Index m) K) (i j k l : Index m) (a : K) :
    (A * Matrix.single i j a) k l = if j = l then A k i * a else 0 := by
  by_cases h : j = l
  · subst l
    simp [Matrix.mul_single_apply_same]
  · simp [Matrix.mul_single_apply_of_ne _ _ _ _ _ (Ne.symm h), h]

private theorem entry_mul (A : Matrix (Index m) (Index m) K) (i j k l : Index m) (a : K) :
    (Matrix.single i j a * A) k l = if i = k then a * A j l else 0 := by
  by_cases h : i = k
  · subst k
    simp [Matrix.single_mul_apply_same]
  · simp [Matrix.single_mul_apply_of_ne _ _ _ _ _ (Ne.symm h), h]

private theorem split_term (r : K) (i : Fin m) :
    changeBasis m r * (Matrix.single (next i) (left i) 1 -
      Matrix.single (mirror (left i)) (mirror (next i)) (if i.val + 1 < m then 1 else 2)) =
      (negativeSimple K (.inl i) +
        if h : i.val + 1 = m then negativeSimple K (.inr ⟨i,h⟩) else 0) * changeBasis m r := by
  by_cases h : i.val + 1 < m
  · simp only [h, ne_of_lt h, ↓reduceDIte, ↓reduceIte, next, left, mirror, add_zero,
      negativeSimple, positiveSimple, rootRow, rootCol, Sum.elim_inl, Sum.swap_inl,
      Matrix.transpose_sub, Matrix.transpose_single, Matrix.mul_sub, Matrix.sub_mul]
    ext k l
    simp only [Matrix.sub_apply, mul_entry, entry_mul, mul_one, one_mul]
    have hc (j : Fin m) (k : Index m) :
        changeBasis m r k (.inl (some j)) = if .inl (some j) = k then 1 else 0 := by
      rcases k with (_ | k) | (_ | k) <;> simp [changeBasis, eq_comm]
    have hc' (j : Fin m) (k : Index m) :
        changeBasis m r k (.inr (some j)) = if .inr (some j) = k then 1 else 0 := by
      rcases k with (_ | k) | (_ | k) <;> simp [changeBasis, eq_comm]
    rw [hc, hc']
    simp [changeBasis]
    congr 1 <;> split_ifs <;> rfl
  · have h' : i.val + 1 = m := by omega
    simp only [h', ↓reduceDIte, ↓reduceIte, next, left, mirror, lt_self_iff_false,
      negativeSimple, positiveSimple, rootRow, rootCol, Sum.elim_inl, Sum.elim_inr,
      Sum.swap_inl, Sum.swap_inr, Matrix.transpose_sub, Matrix.transpose_single,
      Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul]
    ext k l
    simp only [Matrix.sub_apply, Matrix.add_apply, mul_entry, entry_mul, mul_one, one_mul]
    rcases k with (_ | k) | (_ | k) <;> rcases l with (_ | l) | (_ | l) <;>
      simp [changeBasis, eq_comm] <;> split_ifs <;> ring

theorem split_shift (r : K) (m : ℕ) :
    changeBasis m r * shift m K =
      (∑ j : Simple m, negativeSimple K j) * changeBasis m r := by
  let f (i : Fin m) := if h : i.val + 1 = m then negativeSimple K (.inr ⟨i,h⟩) else 0
  have he : ∑ i, f i = ∑ j : {i : Fin m // i.val + 1 = m}, negativeSimple K (.inr j) := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i : Fin m => i.val + 1 = m) f]
    rw [Finset.sum_eq_zero (f := fun i : {x : Fin m // ¬ x.val + 1 = m} => f i)
      (fun i _ => dite_eq_right i.property), add_zero]
    exact Finset.sum_congr rfl fun i _ => dite_eq_left i.property
  rw [shift, Finset.mul_sum, Fintype.sum_sum_type, ← he, ← Finset.sum_add_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => split_term r i

private theorem negative [CharZero F] :
    EvenNegative.{v} m d ((2 : F)⁻¹ • shift m F) := by
  intro K _ _ _ r hr
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨hc, _⟩ := sourceStatement F m d K r hr
  have hmap : ((2 : F)⁻¹ • shift m F).map (algebraMap F K) =
      (2 : K)⁻¹ • shift m K := by
    ext k l
    simp [shift, Matrix.sum_apply, Matrix.single_apply, apply_ite (algebraMap F K),
      show algebraMap F K 2 = 2 by rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]]
  refine ⟨fun _ => (2 : K)⁻¹, fun _ => by simp, ?_⟩
  rw [hmap, Matrix.mul_smul, split_shift, Matrix.smul_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hc), mul_one, Finset.smul_sum]

end EvenShift
open EvenShift

theorem evenShift : EvenShiftStatement.{v} := by
  intro F _ _ m d
  have hS : shift m F ∈ lieSpace m d := by
    rw [test_sum d]
    exact Submodule.sum_mem _ fun i _ => test_mem _ _
  let x : lieSpace m d := ⟨_, (lieSpace m d).smul_mem (2 : F)⁻¹ hS⟩
  have hx : x.val = (2 : F)⁻¹ • shift m F := rfl
  have hp (k : ℕ) : x.val ^ k = 0 ↔ shift m F ^ k = 0 := by
    rw [hx, smul_pow]
    simp
  have hn : IsNilpotent x.val := by
    refine ⟨2*m+1, (hp _).mpr ?_⟩
    exact Matrix.ext fun i j => power F _ _ _ (Nat.lt_succ_of_le (level_le i))
  have hnz : x.val ^ (2*m) ≠ 0 := by
    intro h
    obtain ⟨j, hj, he⟩ : ∃ j : Index m, j ≠ .inr none ∧ level j = 2*m := by
      by_cases hm : m = 0
      · exact ⟨.inl none, by simp, by simp [level, hm]⟩
      · exact ⟨.inr (some ⟨0, by omega⟩), by simp, by simp [level]⟩
    obtain ⟨k, a, ha, hc⟩ := column F j hj
    have hz := hc j
    rw [he, (hp _).mp h, Matrix.zero_apply, ite_eq_left rfl] at hz
    exact ha hz.symm
  refine ⟨x, hx, hn, hnz, negative, ?_, ?_, ?_, ?_⟩
  · intro i j h
    apply lower F i j
    intro he
    exact h (by rw [hx, Matrix.smul_apply, he, smul_zero])
  · intro z
    change Matrix.trace (x.val * z.val) = _
    rw [hx, Matrix.smul_mul, Matrix.trace_smul, trace_shift z, smul_eq_mul,
      inv_mul_cancel_left₀ (by norm_num : (2 : F) ≠ 0)]
  · intro z hz
    apply central z
    have he := hz.eq
    rw [hx, smul_mul_assoc, mul_smul_comm] at he
    exact smul_right_injective _ (by simp : (2 : F)⁻¹ ≠ 0) he
  · have he := ((evenRegularRank F m d x hn).2.mpr hnz)
    have h := LinearMap.finrank_range_add_finrank_ker
      ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp (lieSpace m d).subtype)
    rw [he, EvenLowerRank.dimension] at h
    exact Nat.add_left_cancel (h.trans (by ring))

end Langlands.Endoscopy.Generic
