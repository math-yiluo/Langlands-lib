import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointIsotropic

/-! # Isometries with a prescribed isotropic first column -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned MatrixWeight PinnedRoot OppositeRoot
open scoped Matrix

namespace ClassicalAdjoint

namespace AntiForm

section Lower

variable {d : ℕ} {T : Type} [AddCommGroup T]

theorem zero_ne_inner (j : Fin d) : (0 : Fin (d + 2)) ≠ inner j := (inner_ne_zero j).symm

theorem last_ne_inner (j : Fin d) : Fin.last (d + 1) ≠ inner j := (inner_ne_last j).symm

theorem last_ne_zero' : Fin.last (d + 1) ≠ (0 : Fin (d + 2)) := zero_ne_last.symm

/-- The coefficient of `e last` in the inner columns of `lowerOf`. -/
def kappa (S : Signs (d + 2)) (f : Fin (d + 2) → ℂ) (j : Fin (d + 2)) : ℂ :=
  bil S f (Pi.single j 1) / (f 0 * S.s 0)

/-- The lower triangular matrix with first column `f`, inner columns
`e j - kappa S f j • e last` and last column `(f 0)⁻¹ • e last`. -/
def lowerOf (S : Signs (d + 2)) (f : Fin (d + 2) → ℂ) : Mat (d + 2) := Matrix.of fun i j =>
  if j = 0 then f i
  else if j = Fin.last (d + 1) then (if i = Fin.last (d + 1) then (f 0)⁻¹ else 0)
  else if i = j then 1
  else if i = Fin.last (d + 1) then -kappa S f j
  else 0

omit [AddCommGroup T] in
theorem lowerOf_col_zero (S : Signs (d + 2)) (f : Fin (d + 2) → ℂ) :
    (fun i => lowerOf S f i 0) = f := by
  funext i
  simp [lowerOf]

theorem lowerOf_col_last (S : Signs (d + 2)) (f : Fin (d + 2) → ℂ) :
    (fun i => lowerOf S f i (Fin.last (d + 1))) =
      (f 0)⁻¹ • (Pi.single (Fin.last (d + 1)) 1 : Fin (d + 2) → ℂ) := by
  funext i
  simp only [lowerOf, Matrix.of_apply, last_ne_zero', ↓reduceIte, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

theorem lowerOf_col_inner (S : Signs (d + 2)) (f : Fin (d + 2) → ℂ) (j : Fin d) :
    (fun i => lowerOf S f i (inner j)) = (Pi.single (inner j) 1 : Fin (d + 2) → ℂ) -
      kappa S f (inner j) • (Pi.single (Fin.last (d + 1)) 1 : Fin (d + 2) → ℂ) := by
  funext i
  simp only [lowerOf, Matrix.of_apply, inner_ne_zero, inner_ne_last, ↓reduceIte, Pi.sub_apply,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases h1 : i = inner j
  · subst h1; simp [inner_ne_last]
  · by_cases h2 : i = Fin.last (d + 1)
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem iso_lowerOf (S : Signs (d + 2)) {f : Fin (d + 2) → ℂ} (hf0 : f 0 ≠ 0)
    (hff : bil S f f = 0) : Iso S (lowerOf S f) := by
  have hs := S.ne 0
  have hsl : S.s (Fin.last (d + 1)) = S.ε * S.s 0 := by rw [← rev_zero, S.rev]
  have hfl : bil S f (Pi.single (Fin.last (d + 1)) 1) = f 0 * S.s 0 := by
    rw [bil_single_right, rev_last]
  have hlf : bil S (Pi.single (Fin.last (d + 1)) 1) f = S.ε * S.s 0 * f 0 := by
    rw [bil_single_left, rev_last, hsl]
  have hfE : ∀ j : Fin d,
      bil S f (Pi.single (inner j) 1) = kappa S f (inner j) * (f 0 * S.s 0) := by
    intro j; rw [kappa]; field_simp
  have hEf : ∀ j : Fin d,
      bil S (Pi.single (inner j) 1) f = S.ε * (kappa S f (inner j) * (f 0 * S.s 0)) := by
    intro j; rw [bil_comm, hfE]
  rw [iso_iff]
  intro a b
  rcases cases_inner a with rfl | rfl | ⟨i, rfl⟩ <;>
    rcases cases_inner b with rfl | rfl | ⟨j, rfl⟩ <;>
    simp only [lowerOf_col_zero, lowerOf_col_last, lowerOf_col_inner, bil_sub_left,
      bil_sub_right, bil_smul_left, bil_smul_right, bil_single_single, hff, hfl, hlf, hfE, hEf,
      gramOf_apply, rev_zero, rev_last, inner_rev, zero_ne_last, last_ne_zero', inner_ne_zero,
      inner_ne_last, zero_ne_inner, last_ne_inner, inner_injective.eq_iff, ↓reduceIte, hsl,
      mul_zero, sub_zero]
  all_goals (try field_simp)
  all_goals (try ring)

theorem det_lowerOf (S : Signs (d + 2)) {f : Fin (d + 2) → ℂ} (hf0 : f 0 ≠ 0) :
    (lowerOf S f).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · rw [prod_inner]
    simp [lowerOf, inner_ne_zero, inner_ne_last, hf0]
  · intro i j hij
    have hij' : i < j := hij
    rcases cases_inner j with rfl | rfl | ⟨b, rfl⟩
    · exact absurd hij' (Fin.not_lt_zero _)
    · have : i ≠ Fin.last (d + 1) := ne_of_lt hij'
      simp [lowerOf, this]
    · have h1 : i ≠ inner b := ne_of_lt hij'
      have h2 : i ≠ Fin.last (d + 1) := fun h => by
        rw [h] at hij'; exact absurd hij' (not_lt.mpr (Fin.le_last _))
      simp [lowerOf, inner_ne_zero, inner_ne_last, h1, h2]

theorem blocks_lowerOf (S : Signs (d + 2)) {c : Fin (d + 2) → T} (hc : ∀ a, c a.rev = -c a)
    {f : Fin (d + 2) → ℂ} (hfW : f ∈ classSpace c (c 0)) : Blocks c false (lowerOf S f) := by
  intro i j h
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcl : c (Fin.last (d + 1)) = -c 0 := by rw [← rev_zero, hc]
  rcases cases_inner j with rfl | rfl | ⟨b, rfl⟩
  · simp only [lowerOf, Matrix.of_apply, ↓reduceIte] at h
    exact hfW i h
  · simp only [lowerOf, Matrix.of_apply, last_ne_zero', ↓reduceIte] at h
    split_ifs at h with hi
    · rw [hi]
    · exact absurd rfl h
  · simp only [lowerOf, Matrix.of_apply, inner_ne_zero, inner_ne_last, ↓reduceIte] at h
    split_ifs at h with h1 h2
    · rw [h1]
    · rw [h2, hcl]
      have hk : bil S f (Pi.single (inner b) 1) ≠ 0 := by
        intro h0; apply h; simp [kappa, h0]
      rw [bil_single_right] at hk
      have e := hfW _ (left_ne_zero_of_mul hk)
      rw [hc] at e
      rw [← e, neg_neg]
    · exact absurd rfl h

/-- An isotropic vector of class `c 0` with nonzero coordinate at `0` is the first column of
a block diagonal isometry of determinant one. -/
theorem exists_conj_of_ne_zero (S : Signs (d + 2)) {c : Fin (d + 2) → T}
    (hc : ∀ a, c a.rev = -c a) {f : Fin (d + 2) → ℂ} (hf0 : f 0 ≠ 0)
    (hfW : f ∈ classSpace c (c 0)) (hff : bil S f f = 0) :
    ∃ g : GL (Fin (d + 2)) ℂ, Iso S g.val ∧ g.val.det = 1 ∧ Blocks c false g.val ∧
      g.val *ᵥ Pi.single 0 1 = f := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (lowerOf S f)
    (by rw [det_lowerOf S hf0]; exact one_ne_zero), iso_lowerOf S hf0 hff, det_lowerOf S hf0,
    blocks_lowerOf S hc hfW, ?_⟩
  show lowerOf S f *ᵥ Pi.single 0 1 = f
  rw [mulVec_single_col, lowerOf_col_zero]

end Lower

section Swaps

variable {n : ℕ}

theorem rev_swap (u w a : Fin n) : (Equiv.swap u w a).rev = Equiv.swap u.rev w.rev a.rev :=
  (Fin.rev_injective.swap_apply u w a).symm

theorem swap_rev_comm (u a : Fin n) :
    Equiv.swap u u.rev a.rev = (Equiv.swap u u.rev a).rev := by
  rw [rev_swap, Fin.rev_rev, Equiv.swap_comm]

theorem swap_rev_cases (u a : Fin n) :
    Equiv.swap u u.rev a = a ∨ Equiv.swap u u.rev a = a.rev := by
  rcases eq_or_ne a u with rfl | h1
  · right; exact Equiv.swap_apply_left _ _
  rcases eq_or_ne a u.rev with rfl | h2
  · right; rw [Equiv.swap_apply_right, Fin.rev_rev]
  · left; exact Equiv.swap_apply_of_ne_of_ne h1 h2

theorem class_swap {T : Type} {c : Fin n → T} {u w : Fin n} (h : c u = c w) (a : Fin n) :
    c (Equiv.swap u w a) = c a := by
  rcases eq_or_ne a u with rfl | h1
  · rw [Equiv.swap_apply_left, h]
  rcases eq_or_ne a w with rfl | h2
  · rw [Equiv.swap_apply_right, h]
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem swap_swap_comm {u w u' w' : Fin n} (h1 : u ≠ u') (h2 : u ≠ w') (h3 : w ≠ u')
    (h4 : w ≠ w') (a : Fin n) :
    Equiv.swap u w (Equiv.swap u' w' a) = Equiv.swap u' w' (Equiv.swap u w a) := by
  rcases eq_or_ne a u with rfl | e1
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne h3 h4]
  rcases eq_or_ne a w with rfl | e2
  · rw [Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne h1 h2]
  rcases eq_or_ne a u' with rfl | e3
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm,
      Equiv.swap_apply_of_ne_of_ne e1 e2, Equiv.swap_apply_left]
  rcases eq_or_ne a w' with rfl | e4
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm,
      Equiv.swap_apply_of_ne_of_ne e1 e2, Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_of_ne_of_ne e3 e4, Equiv.swap_apply_of_ne_of_ne e1 e2,
      Equiv.swap_apply_of_ne_of_ne e3 e4]

theorem double_rev_comm {u w : Fin n} (h1 : u ≠ u.rev) (h2 : u ≠ w.rev) (h3 : w ≠ u.rev)
    (h4 : w ≠ w.rev) (a : Fin n) :
    (Equiv.swap u w * Equiv.swap u.rev w.rev) a.rev =
      ((Equiv.swap u w * Equiv.swap u.rev w.rev) a).rev := by
  simp only [Equiv.Perm.mul_apply]
  rw [rev_swap u w, rev_swap u.rev w.rev]
  simp only [Fin.rev_rev]
  exact swap_swap_comm h1 h2 h3 h4 a.rev

theorem mul_rev_cases {π π' : Equiv.Perm (Fin n)} (hπ : ∀ a, π a = a ∨ π a = a.rev)
    (hπc : ∀ a, π a.rev = (π a).rev) (hπ' : ∀ a, π' a = a ∨ π' a = a.rev) (a : Fin n) :
    (π * π') a = a ∨ (π * π') a = a.rev := by
  rw [Equiv.Perm.mul_apply]
  rcases hπ' a with h | h <;> rw [h]
  · exact hπ a
  · rw [hπc]
    rcases hπ a with h' | h' <;> rw [h']
    · right; rfl
    · left; exact Fin.rev_rev a

end Swaps

section Perms

variable {d : ℕ} {T : Type} [AddCommGroup T]

theorem s_of_rev_cases (S : Signs d) (hε : S.ε = 1) {π : Equiv.Perm (Fin d)}
    (hπ : ∀ a, π a = a ∨ π a = a.rev) (a : Fin d) : S.s (π a) = S.s a := by
  rcases hπ a with h | h <;> rw [h]
  rw [S.rev, hε, one_mul]

theorem sign_swap_complex {u w : Fin d} (h : u ≠ w) :
    ((Equiv.Perm.sign (Equiv.swap u w) : ℤ) : ℂ) = -1 := by
  rw [Equiv.Perm.sign_swap h]
  simp

/-- The signed permutation for a nonzero coordinate at an inner `p ≠ p.rev`. -/
theorem sperm_double (S : Signs (d + 2)) {c : Fin (d + 2) → T} (hc : ∀ a, c a.rev = -c a)
    {f : Fin (d + 2) → ℂ} (hfW : f ∈ classSpace c (c 0)) {b : Fin d} (hbr : b ≠ b.rev)
    (hfb : f (inner b) ≠ 0) :
    ∃ (π : Equiv.Perm (Fin (d + 2))) (σ : Fin (d + 2) → ℂ), Iso S (sperm π σ) ∧
      (sperm π σ).det = 1 ∧ Blocks c false (sperm π σ) ∧ (sperm π σ *ᵥ f) 0 ≠ 0 := by
  set p := inner b with hp
  have hpr : p ≠ p.rev := by
    rw [hp, inner_rev]; exact fun e => hbr (inner_injective e)
  have h0r : (0 : Fin (d + 2)) ≠ (0 : Fin (d + 2)).rev := by rw [rev_zero]; exact zero_ne_last
  have h0p : (0 : Fin (d + 2)) ≠ p := zero_ne_inner b
  have h0pr : (0 : Fin (d + 2)) ≠ p.rev := by rw [hp, inner_rev]; exact zero_ne_inner _
  have hp0r : p ≠ (0 : Fin (d + 2)).rev := by rw [rev_zero]; exact inner_ne_last b
  have h0rpr : (0 : Fin (d + 2)).rev ≠ p.rev := fun e => h0p (Fin.rev_injective e)
  have hs0 := S.ne 0
  have hsp := S.ne p
  let π : Equiv.Perm (Fin (d + 2)) :=
    Equiv.swap 0 p * Equiv.swap (0 : Fin (d + 2)).rev p.rev
  let σ : Fin (d + 2) → ℂ := fun a =>
    if a = (0 : Fin (d + 2)).rev then S.s 0 / S.s p else if a = p.rev then S.s p / S.s 0 else 1
  have π0 : π 0 = p := by
    show Equiv.swap 0 p (Equiv.swap (0 : Fin (d + 2)).rev p.rev 0) = p
    rw [Equiv.swap_apply_of_ne_of_ne h0r h0pr, Equiv.swap_apply_left]
  have πp : π p = 0 := by
    show Equiv.swap 0 p (Equiv.swap (0 : Fin (d + 2)).rev p.rev p) = 0
    rw [Equiv.swap_apply_of_ne_of_ne hp0r hpr, Equiv.swap_apply_right]
  have π0r : π (0 : Fin (d + 2)).rev = p.rev := by
    show Equiv.swap 0 p (Equiv.swap (0 : Fin (d + 2)).rev p.rev (0 : Fin (d + 2)).rev) = p.rev
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h0pr.symm hpr.symm]
  have πpr : π p.rev = (0 : Fin (d + 2)).rev := by
    show Equiv.swap 0 p (Equiv.swap (0 : Fin (d + 2)).rev p.rev p.rev) = (0 : Fin (d + 2)).rev
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h0r.symm hp0r.symm]
  have πa : ∀ a, a ≠ 0 → a ≠ p → a ≠ (0 : Fin (d + 2)).rev → a ≠ p.rev → π a = a := by
    intro a e1 e2 e3 e4
    show Equiv.swap 0 p (Equiv.swap (0 : Fin (d + 2)).rev p.rev a) = a
    rw [Equiv.swap_apply_of_ne_of_ne e3 e4, Equiv.swap_apply_of_ne_of_ne e1 e2]
  have hcp : c p = c 0 := hfW p hfb
  refine ⟨π, σ, ?_, ?_, ?_, ?_⟩
  · refine iso_sperm S (double_rev_comm h0r h0pr hp0r hpr) fun a => ?_
    by_cases e1 : a = 0
    · subst e1
      simp only [σ, h0r, h0pr, ↓reduceIte, π0]
      field_simp
    by_cases e2 : a = p
    · subst e2
      simp only [σ, hp0r, hpr, ↓reduceIte, πp, h0rpr.symm]
      field_simp
    by_cases e3 : a = (0 : Fin (d + 2)).rev
    · subst e3
      simp only [σ, ↓reduceIte, π0r, Fin.rev_rev, h0r, h0pr, S.rev]
      field_simp
    by_cases e4 : a = p.rev
    · subst e4
      simp only [σ, h0rpr.symm, ↓reduceIte, πpr, Fin.rev_rev, hp0r, hpr, S.rev]
      field_simp
    · have e3' : a.rev ≠ (0 : Fin (d + 2)).rev := fun e => e1 (Fin.rev_injective e)
      have e4' : a.rev ≠ p.rev := fun e => e2 (Fin.rev_injective e)
      simp only [σ, e3, e4, e3', e4', ↓reduceIte, πa a e1 e2 e3 e4, one_mul]
  · rw [det_sperm]
    simp only [π, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, sign_swap_complex h0p,
      sign_swap_complex h0rpr]
    rw [Fintype.prod_eq_mul (0 : Fin (d + 2)).rev p.rev h0rpr]
    · simp only [σ, h0rpr.symm, ↓reduceIte]
      field_simp
    · intro x hx
      simp only [σ, hx.1, hx.2, ↓reduceIte]
  · refine blocks_sperm σ fun a => ?_
    show c (Equiv.swap 0 p (Equiv.swap (0 : Fin (d + 2)).rev p.rev a)) = c a
    rw [class_swap (c := c) hcp.symm,
      class_swap (c := c) (u := (0 : Fin (d + 2)).rev) (w := p.rev) (by rw [hc, hc, hcp])]
  · rw [sperm_mulVec]
    have : π.symm 0 = p := by rw [Equiv.symm_apply_eq, πp]
    rw [this]
    simp only [σ, hp0r, hpr, ↓reduceIte, one_mul]
    exact hfb

/-- The signed permutation exchanging `0` and `last` for an alternating form. -/
theorem sperm_alt (S : Signs (d + 2)) {c : Fin (d + 2) → T} (hc : ∀ a, c a.rev = -c a)
    (hε : S.ε = -1) (h0 : c 0 = 0) {f : Fin (d + 2) → ℂ} (hl : f (Fin.last (d + 1)) ≠ 0) :
    ∃ (π : Equiv.Perm (Fin (d + 2))) (σ : Fin (d + 2) → ℂ), Iso S (sperm π σ) ∧
      (sperm π σ).det = 1 ∧ Blocks c false (sperm π σ) ∧ (sperm π σ *ᵥ f) 0 ≠ 0 := by
  have h0r : (0 : Fin (d + 2)) ≠ (0 : Fin (d + 2)).rev := by rw [rev_zero]; exact zero_ne_last
  let π : Equiv.Perm (Fin (d + 2)) := Equiv.swap 0 (0 : Fin (d + 2)).rev
  let σ : Fin (d + 2) → ℂ := fun a => if a = (0 : Fin (d + 2)).rev then S.ε else 1
  refine ⟨π, σ, ?_, ?_, ?_, ?_⟩
  · refine iso_sperm S (swap_rev_comm 0) fun a => ?_
    by_cases e1 : a = 0
    · subst e1
      simp only [σ, π, h0r, ↓reduceIte, Equiv.swap_apply_left, S.rev, one_mul, ← mul_assoc,
        S.sq]
    by_cases e2 : a = (0 : Fin (d + 2)).rev
    · subst e2
      simp only [σ, π, ↓reduceIte, Equiv.swap_apply_right, Fin.rev_rev, h0r, mul_one, S.rev]
    · have e2' : a.rev ≠ (0 : Fin (d + 2)).rev := fun e => e1 (Fin.rev_injective e)
      simp only [σ, π, e2, e2', ↓reduceIte, Equiv.swap_apply_of_ne_of_ne e1 e2, one_mul]
  · rw [det_sperm, sign_swap_complex h0r]
    simp [σ, hε]
  · exact blocks_sperm σ (class_swap (by rw [hc, h0, neg_zero]))
  · rw [sperm_mulVec]
    simp only [π, Equiv.symm_swap, Equiv.swap_apply_left, σ, ↓reduceIte, hε, rev_zero]
    exact mul_ne_zero (by norm_num) hl

/-- The signed permutation exchanging `0` with `last` and an inner `p` of class `0` with
`p.rev`, for a symmetric form. -/
theorem sperm_pair (S : Signs (d + 2)) {c : Fin (d + 2) → T} (hc : ∀ a, c a.rev = -c a)
    (hε : S.ε = 1) (h0 : c 0 = 0) {b : Fin d} (hbr : b ≠ b.rev) (hb0 : c (inner b) = 0)
    {f : Fin (d + 2) → ℂ} (hl : f (Fin.last (d + 1)) ≠ 0) :
    ∃ (π : Equiv.Perm (Fin (d + 2))) (σ : Fin (d + 2) → ℂ), Iso S (sperm π σ) ∧
      (sperm π σ).det = 1 ∧ Blocks c false (sperm π σ) ∧ (sperm π σ *ᵥ f) 0 ≠ 0 := by
  set p := inner b with hp
  have hpr : p ≠ p.rev := by
    rw [hp, inner_rev]; exact fun e => hbr (inner_injective e)
  have h0r : (0 : Fin (d + 2)) ≠ (0 : Fin (d + 2)).rev := by rw [rev_zero]; exact zero_ne_last
  let π : Equiv.Perm (Fin (d + 2)) :=
    Equiv.swap 0 (0 : Fin (d + 2)).rev * Equiv.swap p p.rev
  have hcases : ∀ a, π a = a ∨ π a = a.rev :=
    mul_rev_cases (swap_rev_cases 0) (swap_rev_comm 0) (swap_rev_cases p)
  refine ⟨π, fun _ => 1, ?_, ?_, ?_, ?_⟩
  · refine iso_sperm S (fun a => ?_) fun a => ?_
    · show Equiv.swap 0 (0 : Fin (d + 2)).rev (Equiv.swap p p.rev a.rev) =
        (Equiv.swap 0 (0 : Fin (d + 2)).rev (Equiv.swap p p.rev a)).rev
      rw [swap_rev_comm p, swap_rev_comm 0]
    · rw [s_of_rev_cases S hε hcases, one_mul, one_mul]
  · rw [det_sperm]
    simp only [π, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, sign_swap_complex h0r,
      sign_swap_complex hpr, Finset.prod_const_one]
    ring
  · refine blocks_sperm _ fun a => ?_
    show c (Equiv.swap 0 (0 : Fin (d + 2)).rev (Equiv.swap p p.rev a)) = c a
    rw [class_swap (c := c) (u := 0) (w := (0 : Fin (d + 2)).rev) (by rw [hc, h0, neg_zero]),
      class_swap (c := c) (u := p) (w := p.rev) (by rw [hc, hb0, neg_zero])]
  · rw [sperm_mulVec]
    have : π.symm 0 = Fin.last (d + 1) := by
      rw [Equiv.symm_apply_eq]
      show 0 = Equiv.swap 0 (0 : Fin (d + 2)).rev (Equiv.swap p p.rev (Fin.last (d + 1)))
      have e1 : Fin.last (d + 1) ≠ p := last_ne_inner b
      have e2 : Fin.last (d + 1) ≠ p.rev := by rw [hp, inner_rev]; exact last_ne_inner _
      rw [Equiv.swap_apply_of_ne_of_ne e1 e2, ← rev_zero, Equiv.swap_apply_right]
    rw [this, one_mul]
    exact hl

/-- The signed permutation exchanging `0` and `last` and changing the sign of a middle
coordinate of class `0`, for a symmetric form. -/
theorem sperm_middle (S : Signs (d + 2)) {c : Fin (d + 2) → T} (hc : ∀ a, c a.rev = -c a)
    (hε : S.ε = 1) (h0 : c 0 = 0) {b : Fin d} (hbr : b = b.rev)
    {f : Fin (d + 2) → ℂ} (hl : f (Fin.last (d + 1)) ≠ 0) :
    ∃ (π : Equiv.Perm (Fin (d + 2))) (σ : Fin (d + 2) → ℂ), Iso S (sperm π σ) ∧
      (sperm π σ).det = 1 ∧ Blocks c false (sperm π σ) ∧ (sperm π σ *ᵥ f) 0 ≠ 0 := by
  have h0r : (0 : Fin (d + 2)) ≠ (0 : Fin (d + 2)).rev := by rw [rev_zero]; exact zero_ne_last
  have hpr : (inner b).rev = inner b := by rw [inner_rev, ← hbr]
  let π : Equiv.Perm (Fin (d + 2)) := Equiv.swap 0 (0 : Fin (d + 2)).rev
  let σ : Fin (d + 2) → ℂ := fun a => if a = inner b then -1 else 1
  refine ⟨π, σ, ?_, ?_, ?_, ?_⟩
  · refine iso_sperm S (swap_rev_comm 0) fun a => ?_
    rw [s_of_rev_cases S hε (swap_rev_cases 0)]
    by_cases e : a = inner b
    · subst e
      simp only [σ, hpr, ↓reduceIte]
      ring
    · have e' : a.rev ≠ inner b := fun h => e (by rw [← hpr, ← h, Fin.rev_rev])
      simp only [σ, e, e', ↓reduceIte, one_mul]
  · rw [det_sperm, sign_swap_complex h0r]
    simp [σ]
  · exact blocks_sperm σ (class_swap (by rw [hc, h0, neg_zero]))
  · rw [sperm_mulVec]
    simp only [π, Equiv.symm_swap, Equiv.swap_apply_left, σ, rev_zero, last_ne_inner,
      ↓reduceIte, one_mul]
    exact hl

/-- A nonzero isotropic vector of class `c 0` whose coordinate at `0` vanishes is moved to a
vector with nonzero coordinate at `0` by a block diagonal signed permutation isometry of
determinant one, provided it is not excluded by the case condition `hcase` (symmetric form,
`c 0 = 0` and no inner coordinate of class `0`). -/
theorem exists_sperm (S : Signs (d + 2)) {c : Fin (d + 2) → T} (hc : ∀ a, c a.rev = -c a)
    (hT : ∀ γ : T, γ + γ = 0 → γ = 0) {f : Fin (d + 2) → ℂ} (hf : f ≠ 0) (hf0 : f 0 = 0)
    (hfW : f ∈ classSpace c (c 0)) (hff : bil S f f = 0)
    (hcase : S.ε ≠ -1 → c 0 = 0 → (∀ b, c (inner b) ≠ 0) → f 0 ≠ 0) :
    ∃ (π : Equiv.Perm (Fin (d + 2))) (σ : Fin (d + 2) → ℂ), Iso S (sperm π σ) ∧
      (sperm π σ).det = 1 ∧ Blocks c false (sperm π σ) ∧ (sperm π σ *ᵥ f) 0 ≠ 0 := by
  by_cases hex : ∃ b : Fin d, b ≠ b.rev ∧ f (inner b) ≠ 0
  · obtain ⟨b, hbr, hfb⟩ := hex
    exact sperm_double S hc hfW hbr hfb
  push Not at hex
  have hin : ∀ b : Fin d, f (inner b) = 0 := by
    intro b
    by_cases hbr : b = b.rev
    · have key : bil S f f = f (inner b) * S.s (inner b) * f (inner b).rev := by
        rw [bil_apply]
        refine Finset.sum_eq_single (inner b) (fun a _ ha => ?_)
          (fun h => absurd (Finset.mem_univ _) h)
        rcases cases_inner a with rfl | rfl | ⟨j, rfl⟩
        · simp [hf0]
        · simp [Fin.rev_last, hf0]
        · by_cases hj : j = j.rev
          · have hjb : j = b := by
              have h1 := congrArg Fin.val hj
              have h2 := congrArg Fin.val hbr
              simp only [Fin.val_rev] at h1 h2
              exact Fin.ext (by omega)
            exact absurd (congrArg inner hjb) ha
          · simp [hex j hj]
      rw [key, inner_rev, ← hbr] at hff
      rcases mul_eq_zero.mp hff with h | h
      · exact (mul_eq_zero.mp h).resolve_right (S.ne _)
      · exact h
    · exact hex b hbr
  have hl : f (Fin.last (d + 1)) ≠ 0 := by
    intro hl; apply hf; funext a
    rcases cases_inner a with rfl | rfl | ⟨j, rfl⟩
    · exact hf0
    · exact hl
    · exact hin j
  have h0 : c 0 = 0 := by
    apply hT
    have hcl : c (Fin.last (d + 1)) = -c 0 := by rw [← rev_zero, hc]
    have e := hfW _ hl
    rw [hcl] at e
    have h' : c 0 + -c 0 = 0 := add_neg_cancel _
    rwa [e] at h'
  by_cases hε : S.ε = -1
  · exact sperm_alt S hc hε h0 hl
  have hε1 : S.ε = 1 := (mul_self_eq_one_iff.mp S.sq).resolve_right hε
  have hb : ∃ b : Fin d, c (inner b) = 0 := by
    by_contra hno
    push Not at hno
    exact hcase hε h0 hno hf0
  obtain ⟨b, hb0⟩ := hb
  by_cases hbr : b = b.rev
  · exact sperm_middle S hc hε1 h0 hbr hl
  · exact sperm_pair S hc hε1 h0 hbr hb0 hl

/-- A nonzero isotropic vector of class `c 0` satisfying the case condition `hcase` is the
first column of a block diagonal isometry of determinant one. -/
theorem exists_conj_of_isotropic [DecidableEq T] (S : Signs (d + 2)) {c : Fin (d + 2) → T}
    (hc : ∀ a, c a.rev = -c a) (hT : ∀ γ : T, γ + γ = 0 → γ = 0) {f : Fin (d + 2) → ℂ}
    (hf : f ≠ 0) (hfW : f ∈ classSpace c (c 0)) (hff : bil S f f = 0)
    (hcase : S.ε ≠ -1 → c 0 = 0 → (∀ b, c (inner b) ≠ 0) → f 0 ≠ 0) :
    ∃ g : GL (Fin (d + 2)) ℂ, Iso S g.val ∧ g.val.det = 1 ∧ Blocks c false g.val ∧
      g.val *ᵥ Pi.single 0 1 = f := by
  by_cases hf0 : f 0 ≠ 0
  · exact exists_conj_of_ne_zero S hc hf0 hfW hff
  push Not at hf0
  obtain ⟨π, σ, hiso, hdet, hbl, hne⟩ := exists_sperm S hc hT hf hf0 hfW hff hcase
  let R : GL (Fin (d + 2)) ℂ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero (sperm π σ) (by rw [hdet]; exact one_ne_zero)
  have hRv : R.val = sperm π σ := rfl
  obtain ⟨g', hiso', hdet', hbl', hcol⟩ := exists_conj_of_ne_zero S hc hne
    (mulVec_mem_classSpace hbl hfW) (by rw [bil_mulVec hiso, hff])
  refine ⟨R⁻¹ * g', ?_, ?_, ?_, ?_⟩
  · rw [Units.val_mul]
    exact iso_mul (iso_inv (g := R) hiso) hiso'
  · have hinv : (R⁻¹).val.det = 1 := by
      have h := congrArg Matrix.det (congrArg Units.val (inv_mul_cancel R))
      rw [Units.val_mul, Matrix.det_mul, Units.val_one, Matrix.det_one, hRv, hdet,
        mul_one] at h
      exact h
    rw [Units.val_mul, Matrix.det_mul, hinv, hdet', one_mul]
  · rw [Units.val_mul]
    exact blocks_mul c (blocks_inv c (M := R) hbl) hbl'
  · rw [Units.val_mul, ← Matrix.mulVec_mulVec, hcol]
    show (R⁻¹).val *ᵥ (R.val *ᵥ f) = f
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec]

end Perms

end AntiForm

end ClassicalAdjoint

end Langlands.Endoscopy.GenericIntertwining
