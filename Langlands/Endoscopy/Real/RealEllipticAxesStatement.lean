import Langlands.Endoscopy.Real.RealEllipticFiltrationStatement

/-! # Signed vector axes along the type D inversion word -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticSpin EllipticWord EllipticFiltration

namespace EllipticAxes

variable {m n : ℕ}

def perm (b : Word m n) (j : Fin (n+1)) : Equiv.Perm (Index m) :=
  Fin.partialProd (fun i => switch (b i).val) j

@[simp] theorem perm_zero (b : Word m n) : perm b 0 = 1 := by simp [perm]

theorem perm_succ (b : Word m n) (i : Fin n) :
    perm b i.succ = perm b i.castSucc * switch (b i).val := by
  rw [perm, Fin.partialProd_succ]; rfl

def frequency (k : Fin m → ℝ) : Index m → ℂ
  | .inl i => (extend k i : ℂ) * -Complex.I
  | .inr i => -((extend k i : ℂ) * -Complex.I)

theorem switch_swap (a : Upper m) (x : Index m) :
    switch a x.swap = (switch a x).swap := by
  rcases a with ⟨p,b⟩
  have h := distinct p
  cases b <;> cases x <;> simp [switch, Equiv.swap_apply_def, row, col] <;> grind

theorem switch_switch (a : Upper m) (x : Index m) : switch a (switch a x) = x := by
  rcases a with ⟨p,b⟩
  have h := distinct p
  cases b <;> cases x <;> simp [switch, Equiv.swap_apply_def, row, col] <;> grind

theorem perm_swap (b : Word m n) (j : Fin (n+1)) (x : Index m) :
    perm b j x.swap = (perm b j x).swap := by
  induction j using Fin.induction generalizing x with
  | zero => simp
  | succ j ih => rw [perm_succ, Equiv.Perm.mul_apply, switch_swap, ih, Equiv.Perm.mul_apply]

variable [NeZero m]

def vector : Index m → Y m
  | .inl i => twice i
  | .inr i => -twice i

theorem vector_swap (x : Index m) : vector x.swap = -vector x := by
  cases x <;> simp [vector]

theorem vector_difference (a : Upper m) :
    vector (col a) - vector (row a) = (2 : ℤ) • coroot a := by
  rcases a with ⟨p,b⟩
  apply Subtype.ext
  cases b <;> simp [col, row, vector, twice, coroot, smul_add, sub_eq_add_neg]

theorem vector_reflect (a : Upper m) (x : Index m) :
    reflection a (vector x) = vector (switch a x) := by
  have hc : reflection a (vector (col a)) = vector (row a) := by
    have hp : root a (vector (col a)) = 2 := by
      rcases a with ⟨p,b⟩
      cases b <;> simp [root, axis, col, vector, twice_apply, (distinct p).symm]
    change reflectIn _ _ = _
    rw [reflectIn, hp, ← vector_difference, sub_sub_cancel]
  have hr : reflection a (vector (row a)) = vector (col a) := by
    rw [← hc]; exact reflectIn_twice _ _
  have hn : row a ≠ (col a).swap := by
    rcases a with ⟨p,b⟩
    cases b <;> simp [row, col, (distinct p).symm]
  have hn' : col a ≠ (row a).swap := by
    intro h; apply hn; simp [h]
  have hswap (i : Index m) : i ≠ i.swap := by cases i <;> simp
  have h₁ : switch a (col a) = row a := by
    simp [switch, Equiv.swap_apply_def, hn', hswap]
  have h₂ : switch a (row a) = col a := by rw [← h₁, switch_switch]
  by_cases h : x = col a
  · rw [h,h₁,hc]
  by_cases g : x = row a
  · rw [g,h₂,hr]
  by_cases hs : x = (col a).swap
  · rw [hs, switch_swap, h₁, vector_swap, map_neg, hc, vector_swap]
  by_cases gs : x = (row a).swap
  · rw [gs, switch_swap, h₂, vector_swap, map_neg, hr, vector_swap]
  have hz : root a (vector x) = 0 := by
    rcases a with ⟨p,b⟩
    cases b <;> cases x <;> simp [col, row] at h g hs gs <;>
      simp [root, vector, axis, twice_apply, *] <;> grind
  rw [show switch a x = x by simp [switch, Equiv.swap_apply_def, h,g,hs,gs]]
  change reflectIn _ _ = _
  rw [reflectIn,hz,zero_smul,sub_zero]

theorem act_vector (b : Word m n) (j : Fin (n+1)) (x : Index m) :
    act b j (vector x) = vector (perm b j x) := by
  induction j using Fin.induction generalizing x with
  | zero => simp
  | succ j ih =>
    rw [act, Fin.partialProd_succ, LinearEquiv.mul_apply, vector_reflect, perm_succ]
    exact ih _

def ev (k : Fin m → ℝ) (b : Word m n) (j : Fin (n+1)) (x : Index m) : ℂ :=
  frequency k (perm b j x)

omit [NeZero m] in
theorem ev_step (k : Fin m → ℝ) (b : Word m n) (i : Fin n) (x : Index m) :
    ev k b i.succ (switch (b i).val x) = ev k b i.castSucc x := by
  simp only [ev, perm_succ, Equiv.Perm.mul_apply, switch_switch]

def evaluate (k : Fin m → ℝ) : Y m →+ ℂ where
  toFun v := ∑ t, (v.val t : ℂ) * frequency k (.inl t)
  map_zero' := by simp
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]

theorem evaluate_vector (k : Fin m → ℝ) (x : Index m) :
    evaluate k (vector x) = 2 * frequency k x := by
  cases x <;> simp [vector, evaluate, twice_apply, frequency, -Fintype.sum_option]

omit [NeZero m] in
theorem frequency_difference {k : Fin m → ℝ} (ha : StrictAnti k) (hp : ∀ i, 0 < k i)
    (a : Upper m) : frequency k (col a) - frequency k (row a) = (data ha hp a).val := by
  rcases a with ⟨p,b⟩
  cases b <;> simp [frequency, col, row, extend, data, value, sub_mul, add_mul] <;> ring

theorem ev_difference {k : Fin m → ℝ} (ha : StrictAnti k) (hp : ∀ i, 0 < k i)
    (b : Word m n) (e : Fin n ≃ Upper m)
    (he : ∀ i, act b i.castSucc (coroot (b i).val) = coroot (e i)) (i : Fin n) :
    ev k b i.castSucc (col (b i).val) - ev k b i.castSucc (row (b i).val) =
      (data ha hp (e i)).val := by
  have hv := congrArg (act b i.castSucc) (vector_difference (b i).val)
  rw [map_sub, act_vector, act_vector, map_smul, he, ← vector_difference] at hv
  have ht := congrArg (evaluate k) hv
  rw [map_sub, map_sub, evaluate_vector, evaluate_vector, evaluate_vector, evaluate_vector,
    ← mul_sub, ← mul_sub, frequency_difference ha hp] at ht
  exact mul_left_cancel₀ two_ne_zero ht

omit [NeZero m] in
theorem intertwine (k : Fin m → ℝ) (b : Word m n) (i : Fin n) {Q : Mat m}
    (hq : Monomial (switch (b i).val) Q) :
    Q * Matrix.diagonal (ev k b i.castSucc) = Matrix.diagonal (ev k b i.succ) * Q := by
  obtain ⟨s,hs⟩ := hq
  ext x y
  obtain ⟨x,rfl⟩ := (switch (b i).val).surjective x
  by_cases h : x = y <;> simp [Matrix.mul_diagonal, Matrix.diagonal_mul, hs, ev_step, h, mul_comm]

open EllipticKostant

variable {G L : Type*} [Group G] [MulAction G L]

omit [NeZero m] in
theorem conjugate (k : Fin m → ℝ) (b : Word m n) (i : Fin n) (ρ : G →* Mat m)
    (g : G) (hq : Monomial (switch (b i).val) (ρ g⁻¹)) :
    ρ g⁻¹ * Matrix.diagonal (ev k b i.castSucc) * ρ g = Matrix.diagonal (ev k b i.succ) := by
  rw [intertwine k b i hq, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

omit [NeZero m] in
theorem torus_action (k : Fin m → ℝ) (b : Word m n) (i : Fin n) (ρ : G →* Mat m)
    (φ : SL →* G) (hφ : ∀ z, Monomial (switch (b i).val) (ρ (φ (EllipticKostant.reflection z))⁻¹))
    (matrix : L → Mat m) (hinj : Function.Injective matrix)
    (heq : ∀ g x, matrix (g • x) = ρ g * matrix x * ρ g⁻¹)
    (H : Fin (n+1) → L) (hH : ∀ j, matrix (H j) = Matrix.diagonal (ev k b j)) :
    (∀ z, φ (diagonal z) • H i.castSucc = H i.castSucc) ∧ φ lift • H i.succ = H i.castSucc := by
  have h (z : ℂˣ) : φ (EllipticKostant.reflection z) • H i.succ = H i.castSucc := by
    apply eq_inv_smul_iff.mp
    apply hinj
    rw [heq, inv_inv, hH, hH, conjugate k b i ρ _ (hφ z)]
  have hone : diagonal 1 = 1 := by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [diagonal, Matrix.SpecialLinearGroup.diag2_coe]
  have hl : φ lift • H i.succ = H i.castSucc := by
    simpa only [EllipticKostant.reflection, hone, one_mul] using h 1
  refine ⟨fun z => ?_,hl⟩
  simpa only [EllipticKostant.reflection, map_mul, mul_smul, hl] using h z

omit [NeZero m] in
theorem sign_perm (b : Word m n) (j : Fin (n+1)) : Equiv.Perm.sign (perm b j) = 1 := by
  induction j using Fin.induction with
  | zero => simp
  | succ i ih =>
    have h := off_diagonal (b i).val
    have h' : (row (b i).val).swap ≠ (col (b i).val).swap := by
      intro he
      exact h (by simpa using congrArg Sum.swap he)
    rw [perm_succ, map_mul, ih, switch, map_mul, Equiv.Perm.sign_swap h,
      Equiv.Perm.sign_swap h', neg_mul_neg, one_mul, one_mul]

theorem height_vector (x : Index m) : EllipticWord.height m (vector x) = 2 * grade x := by
  cases x <;> simp [EllipticWord.height, vector, EllipticFiltration.grade, LinearMap.sum_apply, axis, twice_apply,
    -Fintype.sum_option, mul_comm]

theorem reverses (b : Word m n) (hn : ∀ i, ∃ j, act b (Fin.last n) (coroot i) = -coroot j)
    (a : Upper m) : grade (perm b (Fin.last n) (col a)) < grade (perm b (Fin.last n) (row a)) := by
  obtain ⟨j,hj⟩ := hn a
  have h := congrArg (act b (Fin.last n)) (vector_difference a)
  rw [map_sub, act_vector, act_vector, map_smul, hj] at h
  have ht := congrArg (EllipticWord.height m) h
  rw [map_sub, height_vector, height_vector, map_smul, map_neg, smul_eq_mul] at ht
  have hp := height_pos j
  omega

end EllipticAxes

open EllipticAxes

/-- Opposition in the even signed permutation group on the vector axes. -/
def RealEllipticAxesStatement : Prop :=
  ∀ (m n : ℕ) [NeZero m] (b : Word m n), (∀ i, ∃ j, act b (Fin.last n) (coroot i) = -coroot j) →
    (∀ i : Fin m, perm b (Fin.last n) (.inl (some i)) = .inr (some i)) ∧
    perm b (Fin.last n) (.inl none) = if Odd m then .inr none else .inl none

namespace EllipticAxes

variable {m n : ℕ} [NeZero m]

theorem ev_last (ha : RealEllipticAxesStatement) (hw : RealEllipticWordStatement)
    (k : Fin m → ℝ) (b : Word m n) (he : remaining (act b (Fin.last n)) = ∅) (x : Index m) :
    ev k b (Fin.last n) x = star (ev k b 0 x) := by
  obtain ⟨h,h'⟩ := ha m n b (negative hw b he)
  have key (i : Half m) : ev k b (Fin.last n) (.inl i) = star (ev k b 0 (.inl i)) := by
    cases i with
    | some i => simp [ev, h, frequency]
    | none =>
      simp only [ev, h']
      split <;> simp [frequency, extend]
  cases x with
  | inl x => exact key x
  | inr x =>
    have hs (j : Fin (n+1)) : ev k b j (.inr x) = -ev k b j (.inl x) := by
      change frequency k (perm b j (Sum.swap (.inl x))) = _
      rw [perm_swap, ev]
      cases perm b j (.inl x) <;> simp [frequency]
    rw [hs, hs, key, star_neg]

theorem endpoint {L : Type*} (ha : RealEllipticAxesStatement) (hw : RealEllipticWordStatement)
    (k : Fin m → ℝ) (b : Word m n) (he : remaining (act b (Fin.last n)) = ∅)
    (matrix : L → Mat m) (hinj : Function.Injective matrix) (τ : L → L)
    (hs : ∀ x i j, matrix (τ x) i j = star (matrix x i j))
    (H : Fin (n+1) → L) (hH : ∀ j, matrix (H j) = Matrix.diagonal (ev k b j)) :
    τ (H 0) = H (Fin.last n) := by
  apply hinj
  ext i j
  rw [hs, hH, hH]
  by_cases hij : i = j <;> simp [hij, ev_last ha hw k b he]

end EllipticAxes

end Langlands.Endoscopy.Real
