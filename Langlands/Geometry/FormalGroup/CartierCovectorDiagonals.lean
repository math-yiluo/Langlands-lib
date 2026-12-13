import Langlands.Geometry.FormalGroup.CartierCovectorBlocks

/-! # Diagonal expansion over Cartier series -/

noncomputable section
set_option autoImplicit false
namespace Langlands.DieudonneCovectors.CartierSeries.Diagonal
open WittCovector

universe u
variable (p : ℕ) [Fact p.Prime] {k : Type u} [Field k]

/-- The exponent in row `i` of the matrix. -/
def exponent (i : ℕ) : ℚ := ((p : ℚ) ^ i)⁻¹

theorem exponent_pos (i : ℕ) : 0 < exponent p i := by
  have hp := (Fact.out : p.Prime).pos
  unfold exponent
  positivity

theorem exponent_spec (i : ℕ) : exponent p i * (p : ℚ)^i = 1 := by
  have hp := (Fact.out : p.Prime).pos
  exact inv_mul_cancel₀ (by positivity)

theorem exponent_allowed (i : ℕ) : Allowed p (exponent p i) :=
  ⟨(exponent_pos p i).le, i, 1, by rw [exponent_spec, Nat.cast_one]⟩

theorem exponent_anti : StrictAnti (exponent p) := by
  have hp : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  intro i j h
  unfold exponent
  exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (pow_lt_pow_right₀ hp h)

theorem exponent_lt (i : ℕ) : exponent p i < p := by
  apply lt_of_le_of_lt ((exponent_anti p).antitone (Nat.zero_le i))
  simp only [exponent, pow_zero, inv_one]
  exact_mod_cast (Fact.out : p.Prime).one_lt

/-- The monomial `a X^(1/p^i)`. -/
def term (i : ℕ) (a : k) : C p k := monomial (exponent p i) (exponent_allowed p i) a

@[simp] theorem coeff_term (i : ℕ) (a : k) (q : ℚ) :
    coeff (term p i a) q = if q = exponent p i then a else 0 := by
  rw [term, coeff_monomial]
  by_cases h : q = exponent p i
  · simp [h, exponent_lt]
  · simp [h]

@[simp] theorem term_zero (i : ℕ) : term p i (0 : k) = 0 := by
  ext q
  simp

theorem term_factor (i : ℕ) (a : k) :
    term p i a = term p i (1 : k) * algebraMap k (C p k) a := by
  change term p i a = monomial _ _ _ * monomial 0 (allowed_zero p) a
  rw [monomial_mul, one_mul]
  simp [term]

omit [Fact p.Prime] in
private theorem mono_pow (q : ℚ) (hq : Allowed p q) (a : k) (n : ℕ) :
    ∃ h : Allowed p (n*q), monomial q hq a ^ n = monomial (n*q) h (a^n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    exact ⟨allowed_zero p, rfl⟩
  | succ n ih =>
    obtain ⟨h, he⟩ := ih
    simp only [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ⟨h.add hq, by rw [he, monomial_mul]⟩

theorem term_pow_zero (a : k) : term p 0 a ^ p = 0 := by
  obtain ⟨h, he⟩ := mono_pow p _ (exponent_allowed p 0) a p
  rw [term, he]
  apply ext
  intro q
  rw [coeff_monomial, coeff_zero]
  simp only [exponent, pow_zero, inv_one, mul_one]
  split_ifs <;> first | rfl | omega | (subst q; simp_all)

theorem term_pow_succ (i : ℕ) (a : k) : term p (i+1) a ^ p = term p i (a^p) := by
  obtain ⟨h, he⟩ := mono_pow p _ (exponent_allowed p (i+1)) a p
  have heq : p * exponent p (i+1) = exponent p i := by
    have hp := (Fact.out : p.Prime).pos
    unfold exponent
    rw [pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [term, he]
  ext q
  rw [coeff_monomial, term, coeff_monomial, heq]

theorem term_nilpotent (i : ℕ) (a : k) : IsNilpotent (term p i a) := by
  induction i generalizing a with
  | zero => exact ⟨p, term_pow_zero p a⟩
  | succ i ih =>
    obtain ⟨n, hn⟩ := ih (a^p)
    exact ⟨p*n, by rw [pow_mul, term_pow_succ, hn]⟩

variable [CharP k p] [PerfectRing k p]

/-- The diagonal starting at `(i,j)`, with at most `m` terms. -/
def ray (a : ℕ → ℕ → k) (m i j : ℕ) : Full p (C p k) :=
  block j m fun l => term p (i+l) (a (i+l) (j+l))

/-- The matrix vanishes when both indices are at least `m`. -/
def Cut (a : ℕ → ℕ → k) (m : ℕ) : Prop := ∀ i j, m ≤ i → m ≤ j → a i j = 0

theorem ray_coeff {a : ℕ → ℕ → k} {m : ℕ} (h : Cut a m) (i j l : ℕ) :
    (ray p a m i j).coeff l = if j ≤ l then term p (i+(l-j)) (a (i+(l-j)) l) else 0 := by
  rw [ray, block_coeff]
  split_ifs with h₁ h₂
  · rw [Nat.add_sub_of_le h₂]
  · omega
  · rw [h _ _ (by omega) (by omega), term_zero]
  · rfl

/-- Partial sum of the diagonals beginning on the first column. -/
def horizontal (a : ℕ → ℕ → k) (m n : ℕ) : Full p (C p k) :=
  ∑ i ∈ Finset.range n, ray p a m i 0

/-- Partial sum of the diagonals beginning on the first row after the origin. -/
def vertical (a : ℕ → ℕ → k) (m n : ℕ) : Full p (C p k) :=
  ∑ j ∈ Finset.range n, ray p a m 0 (j+1)

theorem horizontal_converges (hw : WittSumsStatement p k) {a : ℕ → ℕ → k}
    {m : ℕ} (h : Cut a m) : ∃ z, Converges (horizontal p a m) z := by
  apply converges_partialSums hw (fun i => ray p a m i 0) m
  · intro i j hj
    rw [ray_coeff p h, ite_eq_left (Nat.zero_le j), h _ _ (by omega) (by omega), term_zero]
  intro j
  let t := fun i => exponent p (i+j)
  have ht : StrictAnti t := fun _ _ h' => exponent_anti p (Nat.add_lt_add_right h' _)
  have ha : ∀ i, Allowed p (t i) := fun _ => exponent_allowed p _
  let r := fun i => a (i+j) j
  refine ⟨moving t ht ha r, limit_moving _ _ _ _, fun n => ?_⟩
  rw [evaluate_moving, ray_coeff p h, ite_eq_left (Nat.zero_le _), Nat.sub_zero]
  rfl

omit [PerfectRing k p] in
theorem vertical_rows (a : ℕ → ℕ → k) (m n : ℕ) :
    vertical p a m n = ∑ i ∈ Finset.range m,
      block (i+1) n (fun j => term p i (a i (i+1+j))) := by
  unfold vertical ray block
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [zero_add, show j+1+i = i+1+j by omega]

theorem vertical_converges (a : ℕ → ℕ → k) (m : ℕ) :
    ∃ z, Converges (vertical p a m) z := by
  simp_rw [show vertical p a m = _ from funext (vertical_rows p a m)]
  apply converges_sum (fun i n => block (i+1) n fun j => term p i (a i (i+1+j))) m
  intro i _
  simp_rw [term_factor p i (a i _)]
  exact converges_block (i+1) _ (term_nilpotent p i (1 : k)) _

/-- The sum of both one-sided diagonal limits. -/
def Expands (a : ℕ → ℕ → k) (z : Full p (C p k)) : Prop :=
  ∃ (m : ℕ) (x y : Full p (C p k)), Cut a m ∧ Converges (horizontal p a m) x ∧
    Converges (vertical p a m) y ∧ x+y = z

theorem expands_exists (hw : WittSumsStatement p k) {a : ℕ → ℕ → k} {m : ℕ}
    (h : Cut a m) : ∃ z, Expands p a z := by
  obtain ⟨x, hx⟩ := horizontal_converges p hw h
  obtain ⟨y, hy⟩ := vertical_converges p a m
  exact ⟨x+y, m, x, y, h, hx, hy, rfl⟩

theorem Expands.unique {a : ℕ → ℕ → k} {z z' : Full p (C p k)}
    (hz : Expands p a z) (hz' : Expands p a z') : z = z' := by
  obtain ⟨m, x, y, hm, hx, hy, rfl⟩ := hz
  obtain ⟨l, x', y', hl, hx', hy', rfl⟩ := hz'
  have he : ray p a l = ray p a m := by
    funext i j
    apply Full.ext
    intro n
    rw [ray_coeff p hl, ray_coeff p hm]
  unfold horizontal at hx'
  unfold vertical at hy'
  rw [he] at hx' hy'
  exact congrArg₂ (· + ·) (hx.unique hx') (hy.unique hy')

end Langlands.DieudonneCovectors.CartierSeries.Diagonal
