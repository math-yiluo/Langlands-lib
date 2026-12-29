import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalRootConjugation
import Langlands.Endoscopy.GenericIntertwining.ArthurMeasureConjugation

/-! # The moving roots of `SO_{2m+2}` and `O_{2m+2}` are closed under the binary pairing

Over a field of characteristic different from two and for nonsquare `d`, the rational root
vectors `rootVector m d q` at a position `q` with a
coordinate in the binary plane and at the partner position `rootPair m q` span the root space
of the same relative root. A rotation of the anisotropic binary plane lies in every standard
Levi factor and mixes the two root vectors. Conjugating root groups by it shows that the set
`movingRoots` of two parabolic decompositions with the same Levi factor is closed under
`rootPairOn`.
-/

noncomputable section

open Matrix

namespace Langlands.Endoscopy.GenericIntertwining

universe u v w

namespace ArthurMeasure

variable {L : Type v} [Field L]

/-- If `A B = B A = 0`, the powers of `A + B` of positive exponent are the sums of the
powers. -/
theorem add_pow_succ_of_mul_eq_zero {D : ℕ} {A B : Matrix (Fin D) (Fin D) L} (hAB : A * B = 0)
    (hBA : B * A = 0) (k : ℕ) : (A + B) ^ (k + 1) = A ^ (k + 1) + B ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : A ^ (k + 1) * B = 0 := by rw [pow_succ, mul_assoc, hAB, mul_zero]
    have h2 : B ^ (k + 1) * A = 0 := by rw [pow_succ, mul_assoc, hBA, mul_zero]
    rw [pow_succ (A + B), ih, add_mul, mul_add, mul_add, h1, h2, add_zero, zero_add,
      ← pow_succ, ← pow_succ]

/-- If `A B = B A = 0`, the exponential polynomial of `A + B` is the product of those of `A`
and `B`. -/
theorem expMat_add_of_mul_eq_zero : ∀ {D : ℕ} {A B : Matrix (Fin D) (Fin D) L},
    A * B = 0 → B * A = 0 → expMat (A + B) = expMat A * expMat B
  | 0, A, B, _, _ => by simp [expMat]
  | n + 1, A, B, hAB, hBA => by
    have hpow : ∀ k l : ℕ, A ^ (k + 1) * B ^ (l + 1) = 0 := fun k l => by
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc A, hAB, zero_mul, mul_zero]
    have hSS : (∑ k ∈ Finset.range n, (((k + 1).factorial : L)⁻¹) • A ^ (k + 1)) *
        (∑ l ∈ Finset.range n, (((l + 1).factorial : L)⁻¹) • B ^ (l + 1)) = 0 := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, hpow, smul_zero, smul_zero]
    unfold expMat
    simp only [Finset.sum_range_succ' _ n, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
      one_smul]
    rw [Finset.sum_congr rfl fun k _ => by rw [add_pow_succ_of_mul_eq_zero hAB hBA k, smul_add],
      Finset.sum_add_distrib, add_mul, mul_add, mul_add, hSS, zero_add]
    simp only [mul_one, one_mul]
    abel

/-- **Root groups under a mixing conjugation.** Let `u ∈ G` normalize the subgroup `H`, and
let `X, Y` be matrices with `X Y = Y X = 0` and `u X u⁻¹ = a X + b Y`, `b ≠ 0`. If the root
group `t ↦ exp (t X)` lies in `H`, so does `t ↦ exp (t Y)`. -/
theorem matrixIn_expMat_of_conj {D : ℕ} {G : Subgroup (GeneralLinear D L)} (H : Subgroup G)
    (u : G) (hu : ∀ h : G, h ∈ H → u * h * u⁻¹ ∈ H) {X Y : Matrix (Fin D) (Fin D) L}
    (hXY : X * Y = 0) (hYX : Y * X = 0) (a b : L) (hb : b ≠ 0)
    (hconj : ((u : GeneralLinear D L) : Matrix (Fin D) (Fin D) L) * X *
      (((u : GeneralLinear D L)⁻¹ : GeneralLinear D L) : Matrix (Fin D) (Fin D) L) =
        a • X + b • Y)
    (hX : ∀ t : L, MatrixIn H (expMat (t • X))) (t : L) : MatrixIn H (expMat (t • Y)) := by
  obtain ⟨h₁, h₁H, e₁⟩ := hX (t / b * a)
  obtain ⟨h₂, h₂H, e₂⟩ := hX (t / b)
  refine ⟨h₁⁻¹ * (u * h₂ * u⁻¹), H.mul_mem (H.inv_mem h₁H) (hu h₂ h₂H), ?_⟩
  have hsplit : expMat ((t / b) • (a • X + b • Y)) =
      expMat ((t / b * a) • X) * expMat (t • Y) := by
    rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ t hb]
    exact expMat_add_of_mul_eq_zero
      (by rw [Matrix.smul_mul, Matrix.mul_smul, hXY, smul_zero, smul_zero])
      (by rw [Matrix.smul_mul, Matrix.mul_smul, hYX, smul_zero, smul_zero])
  have e₃ : (((u * h₂ * u⁻¹ : G) : GeneralLinear D L) : Matrix (Fin D) (Fin D) L) =
      expMat ((t / b) • (a • X + b • Y)) := by
    rw [← hconj, show (t / b) • (((u : GeneralLinear D L) : Matrix (Fin D) (Fin D) L) * X *
        (((u : GeneralLinear D L)⁻¹ : GeneralLinear D L) : Matrix (Fin D) (Fin D) L)) =
        ((u : GeneralLinear D L) : Matrix (Fin D) (Fin D) L) * ((t / b) • X) *
        (((u : GeneralLinear D L)⁻¹ : GeneralLinear D L) : Matrix (Fin D) (Fin D) L) by
      rw [Matrix.mul_smul, Matrix.smul_mul], expMat_conj, ← e₂]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
  rw [Subgroup.coe_mul, Units.val_mul, e₃, hsplit, ← e₁, ← Matrix.mul_assoc, Subgroup.coe_inv,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

end ArthurMeasure

namespace EvenOrthogonalArthurMeasure

open EvenOrthogonal.MatrixModel SelfDualBlocks ArthurMeasure

section Rotation

variable {m : ℕ} {F : Type u} [Field F]

/-- The rotation of the binary plane with matrix `[[α, d β], [β, α]]` on the coordinates
`mid m, mid' m` and the identity elsewhere. For `α² - d β² = 1` it preserves the binary
form `2x² - 2d y²`. -/
def rot (d : Fˣ) (α β : F) : Matrix (Coord m) (Coord m) F := Matrix.of fun i j =>
  if i = mid m then (if j = mid m then α else if j = mid' m then d * β else 0)
  else if i = mid' m then (if j = mid m then β else if j = mid' m then α else 0)
  else if i = j then 1 else 0

theorem rot_of_not_bin (d : Fˣ) (α β : F) {i : Coord m} (hi : ¬(i = mid m ∨ i = mid' m))
    (j : Coord m) : (rot d α β : Matrix (Coord m) (Coord m) F) i j = if i = j then 1 else 0 := by
  simp only [not_or] at hi
  simp [rot, hi.1, hi.2]

theorem rot_col_of_not_bin (d : Fˣ) (α β : F) (i : Coord m) {j : Coord m}
    (hj : ¬(j = mid m ∨ j = mid' m)) :
    (rot d α β : Matrix (Coord m) (Coord m) F) i j = if i = j then 1 else 0 := by
  simp only [not_or] at hj
  by_cases h1 : i = mid m
  · subst h1
    simp [rot, hj.1, hj.2, Ne.symm hj.1]
  by_cases h2 : i = mid' m
  · subst h2
    simp [rot, hj.1, hj.2, Ne.symm hj.2]
  simp [rot, h1, h2]

theorem rot_mul_apply (d : Fˣ) (α β : F) (A : Matrix (Coord m) (Coord m) F) (i j : Coord m) :
    ((rot d α β : Matrix (Coord m) (Coord m) F) * A) i j =
      if i = mid m then α * A (mid m) j + d * β * A (mid' m) j
      else if i = mid' m then β * A (mid m) j + α * A (mid' m) j else A i j := by
  have hm := mid_ne_mid' m
  rw [Matrix.mul_apply]
  split_ifs with h1 h2
  · subst h1
    rw [Finset.sum_eq_add_of_mem (mid m) (mid' m) (Finset.mem_univ _) (Finset.mem_univ _) hm]
    · simp [rot, hm.symm]
    · intro c _ hc
      simp [rot, hc.1, hc.2]
  · subst h2
    rw [Finset.sum_eq_add_of_mem (mid m) (mid' m) (Finset.mem_univ _) (Finset.mem_univ _) hm]
    · simp [rot, hm.symm]
    · intro c _ hc
      simp [rot, hc.1, hc.2, hm.symm]
  · rw [Finset.sum_eq_single i]
    · simp [rot, h1, h2]
    · intro c _ hc
      simp [rot, h1, h2, Ne.symm hc]
    · simp

theorem mul_rot_apply (d : Fˣ) (α β : F) (A : Matrix (Coord m) (Coord m) F) (i j : Coord m) :
    (A * (rot d α β : Matrix (Coord m) (Coord m) F)) i j =
      if j = mid m then A i (mid m) * α + A i (mid' m) * β
      else if j = mid' m then A i (mid m) * (d * β) + A i (mid' m) * α else A i j := by
  have hm := mid_ne_mid' m
  rw [Matrix.mul_apply]
  split_ifs with h1 h2
  · subst h1
    rw [Finset.sum_eq_add_of_mem (mid m) (mid' m) (Finset.mem_univ _) (Finset.mem_univ _) hm]
    · simp [rot, hm.symm]
    · intro c _ hc
      simp [rot, hc.1, hc.2]
  · subst h2
    rw [Finset.sum_eq_add_of_mem (mid m) (mid' m) (Finset.mem_univ _) (Finset.mem_univ _) hm]
    · simp [rot, hm.symm]
    · intro c _ hc
      simp [rot, hc.1, hc.2]
  · rw [Finset.sum_eq_single j]
    · simp [rot_col_of_not_bin d α β j (by tauto)]
    · intro c _ hc
      simp [rot_col_of_not_bin d α β c (show ¬(j = mid m ∨ j = mid' m) by tauto), hc]
    · simp

theorem bin_trichotomy (i : Coord m) : i = mid m ∨ i = mid' m ∨ ¬(i = mid m ∨ i = mid' m) := by
  tauto

variable {d : Fˣ} {α β : F}

theorem rot_mul_rot (h : α ^ 2 - d * β ^ 2 = 1) :
    (rot d α β : Matrix (Coord m) (Coord m) F) * rot d α (-β) = 1 := by
  have hm := mid_ne_mid' m
  ext i j
  rw [rot_mul_apply]
  rcases bin_trichotomy i with rfl | rfl | hi <;> rcases bin_trichotomy j with rfl | rfl | hj
  · simp [rot, hm.symm]; linear_combination h
  · simp [rot, hm, hm.symm]; ring
  · simp only [not_or] at hj; simp [rot, hj.1, hj.2, Ne.symm hj.1]
  · simp [rot, hm, hm.symm]; ring
  · simp [rot, hm, hm.symm]; linear_combination h
  · simp only [not_or] at hj; simp [rot, hj.1, hj.2, hm, Ne.symm hj.2]
  · simp only [not_or] at hi; simp [rot_of_not_bin d α (-β) (show ¬(i = mid m ∨ i = mid' m) by tauto), hi.1, hi.2, Ne.symm hi.1]
  · simp only [not_or] at hi; simp [rot_of_not_bin d α (-β) (show ¬(i = mid m ∨ i = mid' m) by tauto), hi.1, hi.2, Ne.symm hi.2]
  · have hi' := hi
    simp only [not_or] at hi'
    simp [hi'.1, hi'.2, rot_of_not_bin d α (-β) hi, Matrix.one_apply]

/-- The rotation `rot d α β` as an invertible matrix, with inverse `rot d α (-β)`. -/
def rotGL (d : Fˣ) (α β : F) (h : α ^ 2 - d * β ^ 2 = 1) :
    GeneralLinear (SplitBC.size .sp (m + 1)) F :=
  ⟨rot d α β, rot d α (-β), rot_mul_rot h,
    by simpa only [neg_neg] using rot_mul_rot (d := d) (α := α) (β := -β) (by rw [neg_sq]; exact h)⟩

theorem transpose_mul_monomial_apply (A : Matrix (Coord m) (Coord m) F)
    (σ : Equiv.Perm (Coord m)) (c : Coord m → Fˣ) (i k : Coord m) :
    (Aᵀ * (monomial σ c : Matrix (Coord m) (Coord m) F)) i k = A (σ k) i * c k := by
  rw [Matrix.mul_apply]
  simp [monomial_apply, Matrix.transpose_apply, mul_ite, Finset.sum_ite_eq']

variable [NeZero (2 : F)]

/-- The rotation preserves the Gram matrix `gramUnit m d`. -/
theorem rot_isometry (h : α ^ 2 - d * β ^ 2 = 1) :
    (rot d α β : Matrix (Coord m) (Coord m) F)ᵀ *
        (gramUnit m d : Matrix (Coord m) (Coord m) F) * rot d α β =
      (gramUnit m d : Matrix (Coord m) (Coord m) F) := by
  have hm := mid_ne_mid' m
  ext i j
  rw [mul_rot_apply]
  change _ = (monomial (pairPerm m) (gramCoeff m d) : Matrix (Coord m) (Coord m) F) i j
  simp only [gramUnit, transpose_mul_monomial_apply, monomial_apply, pairPerm_mid, pairPerm_mid']
  rcases bin_trichotomy j with rfl | rfl | hj
  · simp only [↓reduceIte, hm.symm, pairPerm_mid, pairPerm_mid']
    rcases bin_trichotomy i with rfl | rfl | hi
    · simp [rot, gramCoeff, hm.symm]; linear_combination 2 * h
    · simp [rot, gramCoeff, hm, hm.symm]; ring
    · simp only [not_or] at hi
      simp [rot_col_of_not_bin d α β _ (show ¬(i = mid m ∨ i = mid' m) by tauto), hi.1, hi.2,
        Ne.symm hi.1, Ne.symm hi.2]
  · simp only [↓reduceIte, hm, hm.symm, pairPerm_mid, pairPerm_mid']
    rcases bin_trichotomy i with rfl | rfl | hi
    · simp [rot, gramCoeff, hm, hm.symm]; ring
    · simp [rot, gramCoeff, hm, hm.symm]; linear_combination (-(2 * (d : F))) * h
    · simp only [not_or] at hi
      simp [rot_col_of_not_bin d α β _ (show ¬(i = mid m ∨ i = mid' m) by tauto), hi.1, hi.2,
        Ne.symm hi.1, Ne.symm hi.2]
  · simp only [not_or] at hj
    have hp : ¬(pairPerm m j = mid m ∨ pairPerm m j = mid' m) := by
      rw [pairPerm_of_ne hj.1 hj.2]
      rintro (e | e)
      · exact hj.2 (by rw [← Fin.rev_rev j, e, rev_mid])
      · exact hj.1 (by rw [← Fin.rev_rev j, e, rev_mid'])
    simp only [hj.1, hj.2, ↓reduceIte, rot_of_not_bin d α β hp]
    by_cases e : i = pairPerm m j
    · simp [e]
    · simp [e, Ne.symm e]

theorem rot_apply_mid (i : Coord m) : (rot d α β : Matrix (Coord m) (Coord m) F) i (mid m) =
    if i = mid m then α else if i = mid' m then β else 0 := by
  have hm := mid_ne_mid' m
  by_cases h1 : i = mid m
  · subst h1
    simp [rot]
  by_cases h2 : i = mid' m
  · subst h2
    simp [rot, hm.symm]
  simp [rot, h1, h2]

theorem rot_apply_mid' (i : Coord m) : (rot d α β : Matrix (Coord m) (Coord m) F) i (mid' m) =
    if i = mid m then d * β else if i = mid' m then α else 0 := by
  have hm := mid_ne_mid' m
  by_cases h1 : i = mid m
  · subst h1
    simp [rot, hm.symm]
  by_cases h2 : i = mid' m
  · subst h2
    simp [rot, hm.symm]
  simp [rot, h1, h2]

theorem rot_mid_apply (j : Coord m) : (rot d α β : Matrix (Coord m) (Coord m) F) (mid m) j =
    if j = mid m then α else if j = mid' m then d * β else 0 := by
  simp [rot]

theorem rot_mid'_apply (j : Coord m) : (rot d α β : Matrix (Coord m) (Coord m) F) (mid' m) j =
    if j = mid m then β else if j = mid' m then α else 0 := by
  simp [rot, (mid_ne_mid' m).symm]

theorem rootPair_mid_left {y : Coord m} (hy : ¬(y = mid m ∨ y = mid' m)) :
    rootPair m (mid m, y) = (mid' m, y) := by
  unfold rootPair
  simp only [hy, ↓reduceIte, binSwap, Equiv.swap_apply_left]

theorem rootPair_mid'_left {y : Coord m} (hy : ¬(y = mid m ∨ y = mid' m)) :
    rootPair m (mid' m, y) = (mid m, y) := by
  unfold rootPair
  simp only [hy, ↓reduceIte, binSwap, Equiv.swap_apply_right]

theorem rootPair_mid_right (x : Coord m) : rootPair m (x, mid m) = (x, mid' m) := by
  unfold rootPair
  simp [binSwap]

theorem rootPair_mid'_right (x : Coord m) : rootPair m (x, mid' m) = (x, mid m) := by
  unfold rootPair
  simp [binSwap]

/-- Conjugating the matrix unit at a position of `roots m` with a coordinate in the binary
plane by the rotation gives `α` times it plus a nonzero multiple of the matrix unit at the
partner position. -/
theorem rot_conj_single (hβ : β ≠ 0) {q : Coord m × Coord m} (hq : q ∈ roots m)
    (hb : (q.1 = mid m ∨ q.1 = mid' m) ∨ (q.2 = mid m ∨ q.2 = mid' m)) :
    ∃ b : F, b ≠ 0 ∧
      (rot d α β : Matrix (Coord m) (Coord m) F) * Matrix.single q.1 q.2 1 * rot d α (-β) =
        α • Matrix.single q.1 q.2 1 + b • Matrix.single (rootPair m q).1 (rootPair m q).2 1 := by
  have hm := mid_ne_mid' m
  have hnb := not_both_bin hq
  obtain ⟨x, y⟩ := q
  simp only at hb hnb ⊢
  rcases hb with (rfl | rfl) | (rfl | rfl)
  · have hy : ¬(y = mid m ∨ y = mid' m) := fun e => hnb ⟨Or.inl rfl, e⟩
    refine ⟨β, hβ, ?_⟩
    rw [rootPair_mid_left hy, mul_single_mul]
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul, rot_apply_mid, rot_of_not_bin d α (-β) hy]
    rcases bin_trichotomy i with rfl | rfl | hi
    · by_cases hj : y = j <;> simp [hj, hm, hm.symm]
    · by_cases hj : y = j <;> simp [hj, hm, hm.symm]
    · simp only [not_or] at hi
      simp [hi.1, hi.2, Ne.symm hi.1, Ne.symm hi.2]
  · have hy : ¬(y = mid m ∨ y = mid' m) := fun e => hnb ⟨Or.inr rfl, e⟩
    refine ⟨d * β, mul_ne_zero d.ne_zero hβ, ?_⟩
    rw [rootPair_mid'_left hy, mul_single_mul]
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul, rot_apply_mid', rot_of_not_bin d α (-β) hy]
    rcases bin_trichotomy i with rfl | rfl | hi
    · by_cases hj : y = j <;> simp [hj, hm, hm.symm]
    · by_cases hj : y = j <;> simp [hj, hm, hm.symm]
    · simp only [not_or] at hi
      simp [hi.1, hi.2, Ne.symm hi.1, Ne.symm hi.2]
  · have hx : ¬(x = mid m ∨ x = mid' m) := fun e => hnb ⟨e, Or.inl rfl⟩
    refine ⟨d * -β, mul_ne_zero d.ne_zero (neg_ne_zero.mpr hβ), ?_⟩
    rw [rootPair_mid_right, mul_single_mul]
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul, rot_col_of_not_bin d α β i hx, rot_mid_apply]
    by_cases hi : i = x
    · subst hi
      rcases bin_trichotomy j with rfl | rfl | hj
      · simp [hm, hm.symm]
      · simp [hm, hm.symm]
      · simp only [not_or] at hj
        simp [hj.1, hj.2, Ne.symm hj.1, Ne.symm hj.2]
    · simp [hi, Ne.symm hi]
  · have hx : ¬(x = mid m ∨ x = mid' m) := fun e => hnb ⟨e, Or.inr rfl⟩
    refine ⟨-β, neg_ne_zero.mpr hβ, ?_⟩
    rw [rootPair_mid'_right, mul_single_mul]
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul, rot_col_of_not_bin d α β i hx, rot_mid'_apply]
    by_cases hi : i = x
    · subst hi
      rcases bin_trichotomy j with rfl | rfl | hj
      · simp [hm, hm.symm]
      · simp [hm, hm.symm]
      · simp only [not_or] at hj
        simp [hj.1, hj.2, Ne.symm hj.1, Ne.symm hj.2]
    · simp [hi, Ne.symm hi]

theorem skew_add (J : GeneralLinear (SplitBC.size .sp (m + 1)) F)
    (A B : Matrix (Coord m) (Coord m) F) : skew m J (A + B) = skew m J A + skew m J B := by
  unfold skew
  rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
  abel

/-- Conjugating the root vector at a position of `roots m` with a coordinate in the binary
plane by the rotation gives `α` times it plus a nonzero multiple of the root vector at the
partner position. -/
theorem rot_conj_rootVector (h : α ^ 2 - d * β ^ 2 = 1) (hβ : β ≠ 0) {q : Coord m × Coord m}
    (hq : q ∈ roots m) (hb : (q.1 = mid m ∨ q.1 = mid' m) ∨ (q.2 = mid m ∨ q.2 = mid' m)) :
    ∃ b : F, b ≠ 0 ∧
      ((rotGL (m := m) d α β h : GeneralLinear _ F) : Matrix (Coord m) (Coord m) F) *
          rootVector m d q *
          (((rotGL (m := m) d α β h)⁻¹ : GeneralLinear _ F) : Matrix (Coord m) (Coord m) F) =
        α • rootVector m d q + b • rootVector m d (rootPair m q) := by
  obtain ⟨b, hb0, e⟩ := rot_conj_single (d := d) (α := α) hβ hq hb
  refine ⟨b, hb0, ?_⟩
  unfold rootVector
  rw [conj_skew m (rotGL d α β h) (gramUnit m d) (gramUnit m d) (rot_isometry h)]
  change skew m _ ((rot d α β : Matrix (Coord m) (Coord m) F) * Matrix.single q.1 q.2 1 *
    rot d α (-β)) = _
  rw [e, skew_add, skew_smul, skew_smul]

theorem rootPair_hasBin {q : Coord m × Coord m}
    (hb : (q.1 = mid m ∨ q.1 = mid' m) ∨ (q.2 = mid m ∨ q.2 = mid' m)) :
    ((rootPair m q).1 = mid m ∨ (rootPair m q).1 = mid' m) ∨
      ((rootPair m q).2 = mid m ∨ (rootPair m q).2 = mid' m) := by
  unfold rootPair
  by_cases h2 : q.2 = mid m ∨ q.2 = mid' m
  · rw [if_pos h2]
    exact Or.inr (binSwap_bin.mpr h2)
  · rw [if_neg h2]
    exact Or.inl (binSwap_bin.mpr (hb.resolve_right h2))

theorem pairPerm_ne_self {x : Coord m} (hx : ¬(x = mid m ∨ x = mid' m)) : pairPerm m x ≠ x := by
  simp only [not_or] at hx
  rw [pairPerm_of_ne hx.1 hx.2]
  intro e
  have h1 := val_revPerm m x
  rw [Fin.revPerm_apply, e] at h1
  have h2 := coord_lt m x
  omega

theorem pairPerm_symm (x : Coord m) : (pairPerm m).symm x = pairPerm m x := by
  rw [Equiv.symm_apply_eq, (isRootPairing_pair m).invol]

theorem single_sub_mul_single_sub {x y z w x' y' z' w' : Coord m} (c c' : F)
    (h1 : y ≠ x') (h2 : y ≠ z') (h3 : w ≠ x') (h4 : w ≠ z') :
    (Matrix.single x y (1 : F) - c • Matrix.single z w 1) *
      (Matrix.single x' y' 1 - c' • Matrix.single z' w' 1) = 0 := by
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul]
  rw [Matrix.single_mul_single_of_ne (1 : F) x y x' h1,
    Matrix.single_mul_single_of_ne (1 : F) x y z' h2,
    Matrix.single_mul_single_of_ne (1 : F) z w x' h3,
    Matrix.single_mul_single_of_ne (1 : F) z w z' h4]
  simp

theorem rootVector_mul_rootVector_eq_zero (d : Fˣ) {q q' : Coord m × Coord m}
    (h1 : q.2 ≠ q'.1) (h2 : q.2 ≠ pairPerm m q'.2) (h3 : pairPerm m q.1 ≠ q'.1)
    (h4 : q.1 ≠ q'.2) : rootVector m d q * rootVector m d q' = 0 := by
  unfold rootVector gramUnit
  rw [skew_monomial_single, skew_monomial_single]
  simp only [pairPerm_symm]
  exact single_sub_mul_single_sub _ _ h1 h2 h3 (fun e => h4 ((pairPerm m).injective e))

/-- The root vectors at a position of `roots m` with a coordinate in the binary plane and at
its partner position multiply to zero in both orders. -/
theorem rootVector_mul_rootPair {q : Coord m × Coord m} (hq : q ∈ roots m)
    (hb : (q.1 = mid m ∨ q.1 = mid' m) ∨ (q.2 = mid m ∨ q.2 = mid' m)) (d : Fˣ) :
    rootVector m d q * rootVector m d (rootPair m q) = 0 ∧
      rootVector m d (rootPair m q) * rootVector m d q = 0 := by
  have hm := mid_ne_mid' m
  have hnb := not_both_bin hq
  obtain ⟨x, y⟩ := q
  simp only at hb hnb ⊢
  rcases hb with (rfl | rfl) | (rfl | rfl)
  · have hy : ¬(y = mid m ∨ y = mid' m) := fun e => hnb ⟨Or.inl rfl, e⟩
    have hpy := pairPerm_ne_self hy
    have hy1 : y ≠ mid m := fun e => hy (Or.inl e)
    have hy2 : y ≠ mid' m := fun e => hy (Or.inr e)
    rw [rootPair_mid_left hy]
    refine ⟨rootVector_mul_rootVector_eq_zero d ?_ ?_ ?_ ?_,
      rootVector_mul_rootVector_eq_zero d ?_ ?_ ?_ ?_⟩ <;>
    simp only [ne_eq, pairPerm_mid, pairPerm_mid'] <;>
    first | assumption | exact Ne.symm ‹_›
  · have hy : ¬(y = mid m ∨ y = mid' m) := fun e => hnb ⟨Or.inr rfl, e⟩
    have hpy := pairPerm_ne_self hy
    have hy1 : y ≠ mid m := fun e => hy (Or.inl e)
    have hy2 : y ≠ mid' m := fun e => hy (Or.inr e)
    rw [rootPair_mid'_left hy]
    refine ⟨rootVector_mul_rootVector_eq_zero d ?_ ?_ ?_ ?_,
      rootVector_mul_rootVector_eq_zero d ?_ ?_ ?_ ?_⟩ <;>
    simp only [ne_eq, pairPerm_mid, pairPerm_mid'] <;>
    first | assumption | exact Ne.symm ‹_›
  · have hx : ¬(x = mid m ∨ x = mid' m) := fun e => hnb ⟨e, Or.inl rfl⟩
    have hpx := pairPerm_ne_self hx
    have hx1 : x ≠ mid m := fun e => hx (Or.inl e)
    have hx2 : x ≠ mid' m := fun e => hx (Or.inr e)
    rw [rootPair_mid_right]
    refine ⟨rootVector_mul_rootVector_eq_zero d ?_ ?_ ?_ ?_,
      rootVector_mul_rootVector_eq_zero d ?_ ?_ ?_ ?_⟩ <;>
    simp only [ne_eq, pairPerm_mid, pairPerm_mid'] <;>
    first | assumption | exact Ne.symm ‹_›
  · have hx : ¬(x = mid m ∨ x = mid' m) := fun e => hnb ⟨e, Or.inr rfl⟩
    have hpx := pairPerm_ne_self hx
    have hx1 : x ≠ mid m := fun e => hx (Or.inl e)
    have hx2 : x ≠ mid' m := fun e => hx (Or.inr e)
    rw [rootPair_mid'_right]
    refine ⟨rootVector_mul_rootVector_eq_zero d ?_ ?_ ?_ ?_,
      rootVector_mul_rootVector_eq_zero d ?_ ?_ ?_ ?_⟩ <;>
    simp only [ne_eq, pairPerm_mid, pairPerm_mid'] <;>
    first | assumption | exact Ne.symm ‹_›

/-- **The moving roots are closed under the binary pairing.** If `u ∈ M` acts by a rotation
of the binary plane with `β ≠ 0`, then for any two parabolic decompositions `Q, Q'` with Levi
factor `M`, the set `movingRoots` of the rational root vectors is closed under `rootPairOn`. -/
theorem movingRoots_rootPair {G : Subgroup (GeneralLinear (SplitBC.size .sp (m + 1)) F)}
    [TopologicalSpace G] {M : Subgroup G} (u : G) (huM : u ∈ M) (h : α ^ 2 - d * β ^ 2 = 1)
    (hβ : β ≠ 0)
    (hu : ((u : GeneralLinear (SplitBC.size .sp (m + 1)) F) : Matrix (Coord m) (Coord m) F) =
      rot d α β)
    (Q Q' : LeviParabolic M) {q : roots m}
    (hq : q ∈ movingRoots F (fun q : roots m => rootVector m d q.1) Q.N Q'.N) :
    rootPairOn q ∈ movingRoots F (fun q : roots m => rootVector m d q.1) Q.N Q'.N := by
  by_cases hb : (q.1.1 = mid m ∨ q.1.1 = mid' m) ∨ (q.1.2 = mid m ∨ q.1.2 = mid' m)
  swap
  · have hfix : rootPairOn q = q := by
      apply Subtype.ext
      have h2 : ¬(q.1.2 = mid m ∨ q.1.2 = mid' m) := fun e => hb (Or.inr e)
      have h1 : ¬(q.1.1 = mid m ∨ q.1.1 = mid' m) := fun e => hb (Or.inl e)
      simp only [not_or] at h1
      change rootPair m q.1 = q.1
      unfold rootPair
      rw [if_neg h2, binSwap, Equiv.swap_apply_of_ne_of_ne h1.1 h1.2]
    rw [hfix]
    exact hq
  have hU : (u : GeneralLinear (SplitBC.size .sp (m + 1)) F) = rotGL d α β h := Units.ext hu
  have hnorm : ∀ (H : LeviParabolic M) (g : G), g ∈ H.N → u * g * u⁻¹ ∈ H.N := fun H g hg =>
    (Subgroup.mem_normalizer_iff.mp (H.split.levi_le_normalizer huM) g).mp hg
  obtain ⟨b, hb0, e⟩ := rot_conj_rootVector h hβ q.2 hb
  obtain ⟨b', hb0', e'⟩ := rot_conj_rootVector h hβ (rootPair_mem q.2) (rootPair_hasBin hb)
  rw [rootPair_rootPair] at e'
  obtain ⟨h0, h0'⟩ := rootVector_mul_rootPair q.2 hb d
  have hconj : ((u : GeneralLinear (SplitBC.size .sp (m + 1)) F) : Matrix (Coord m) (Coord m) F) * rootVector m d q.1 *
      (((u : GeneralLinear (SplitBC.size .sp (m + 1)) F)⁻¹ : GeneralLinear (SplitBC.size .sp (m + 1)) F) : Matrix (Coord m) (Coord m) F) =
        α • rootVector m d q.1 + b • rootVector m d (rootPair m q.1) := by
    rw [hU]
    exact e
  have hconj' : ((u : GeneralLinear (SplitBC.size .sp (m + 1)) F) : Matrix (Coord m) (Coord m) F) *
      rootVector m d (rootPair m q.1) *
      (((u : GeneralLinear (SplitBC.size .sp (m + 1)) F)⁻¹ : GeneralLinear (SplitBC.size .sp (m + 1)) F) : Matrix (Coord m) (Coord m) F) =
        α • rootVector m d (rootPair m q.1) + b' • rootVector m d q.1 := by
    rw [hU]
    exact e'
  simp only [movingRoots, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  exact ⟨fun t => matrixIn_expMat_of_conj Q'.N u (hnorm Q') h0 h0' α b hb0 hconj hq.1 t,
    fun hall => hq.2 fun t => matrixIn_expMat_of_conj Q.N u (hnorm Q) h0' h0 α b' hb0' hconj'
      hall t⟩

end Rotation

section FullLevi

open ClassicalTits ClassicalTits.Even

variable {m : ℕ} {F : Type u} [Field F] [NeZero (2 : F)] {d : Fˣ}

theorem stableFlag_wing_eq_none {s : EvenOrthogonal.StandardFlag m d} (hs : s.wing = none) :
    (stableFlag s).wing = none := by
  unfold stableFlag
  split_ifs
  · rfl
  · exact hs

theorem wing_eq_none_of_not_sq (hd : ¬∃ w : F, w ^ 2 = d.val) (s : EvenOrthogonal.StandardFlag m d) :
    s.wing = none := by
  rcases hw : s.wing with _ | r
  · rfl
  · exact absurd ⟨r.1, r.2⟩ hd

/-- A rotation of the binary plane lies in the block Levi subgroup, conjugated by `basis t`,
of the label shape of every flag `t` without wing. -/
theorem rotGL_mem_levi {α β : F} (h : α ^ 2 - d * β ^ 2 = 1)
    {t : EvenOrthogonal.StandardFlag m d} (ht : t.wing = none) :
    rotGL (m := m) d α β h ∈ Aubert.General.conjugateSubgroup (basis t)
      ((SelfDualBlocks.shape (SplitBC.cutLabel .sp (cells t))).leviSubgroup F) := by
  obtain ⟨c, w⟩ := t
  simp only at ht
  subst ht
  rw [Aubert.General.mem_conjugateSubgroup,
    show basis (⟨c, none⟩ : EvenOrthogonal.StandardFlag m d) = 1 from rfl, inv_one, one_mul,
    mul_one, show cells (⟨c, none⟩ : EvenOrthogonal.StandardFlag m d) = c.widen from rfl,
    SelfDualBlocks.mem_leviSubgroup_iff F (SplitBC.cutLabel_monotone _)]
  intro x y hxy
  change (rot d α β : Matrix (Coord m) (Coord m) F) x y = 0
  have hm := mid_ne_mid' m
  have h0 := cutLabel_widen_mid c
  have h0' := cutLabel_widen_mid' c
  rcases bin_trichotomy x with rfl | rfl | hx
  · rcases bin_trichotomy y with rfl | rfl | hy
    · exact absurd rfl hxy
    · exact absurd (h0.trans h0'.symm) hxy
    · simp only [not_or] at hy
      simp [rot, hy.1, hy.2]
  · rcases bin_trichotomy y with rfl | rfl | hy
    · exact absurd (h0'.trans h0.symm) hxy
    · exact absurd rfl hxy
    · simp only [not_or] at hy
      simp [rot, hm.symm, hy.1, hy.2]
  · rw [rot_of_not_bin d α β hx, if_neg]
    rintro rfl
    exact hxy rfl

/-- When `d` is not a square, every rotation of the binary plane preserving the form lies in
the Levi factor `fullM s` of every standard parabolic of `O_{2m+2}`. -/
theorem rot_mem_fullM (hd : ¬∃ w : F, w ^ 2 = d.val) {α β : F} (h : α ^ 2 - d * β ^ 2 = 1)
    (s : EvenOrthogonal.StandardFlag m d) :
    ∃ u : fullPoints m d, u ∈ fullM s ∧
      ((u : GeneralLinear (SplitBC.size .sp (m + 1)) F) : Matrix (Coord m) (Coord m) F) =
        rot d α β := by
  have hmem : rotGL (m := m) d α β h ∈ fullPoints m d := by
    rw [fullPoints, UnitaryGroup.mem_ofForm_iff]
    simp only [AlgHom.coe_id, Matrix.map_id]
    exact rot_isometry h
  exact ⟨⟨rotGL d α β h, hmem⟩,
    rotGL_mem_levi h (stableFlag_wing_eq_none (wing_eq_none_of_not_sq hd s)), rfl⟩

/-- When `d` is not a square, the Levi factor `fullM s` of every standard parabolic of
`O_{2m+2}` contains a rotation of the binary plane with `β ≠ 0`, namely
`α = (1 + d) / (1 - d)`, `β = 2 / (1 - d)`. -/
theorem exists_rot_mem_fullM (hd : ¬∃ w : F, w ^ 2 = d.val)
    (s : EvenOrthogonal.StandardFlag m d) :
    ∃ (α β : F) (u : fullPoints m d), α ^ 2 - d * β ^ 2 = 1 ∧ β ≠ 0 ∧ u ∈ fullM s ∧
      ((u : GeneralLinear (SplitBC.size .sp (m + 1)) F) : Matrix (Coord m) (Coord m) F) =
        rot d α β := by
  have hd1 : (1 : F) - d ≠ 0 := fun e => hd ⟨1, by linear_combination e⟩
  have h : ((1 + d) / (1 - d)) ^ 2 - d * (2 / (1 - d)) ^ 2 = (1 : F) := by
    field_simp
    ring
  obtain ⟨u, hu, e⟩ := rot_mem_fullM hd h s
  exact ⟨_, _, u, h, div_ne_zero two_ne_zero hd1, hu, e⟩

end FullLevi

section SpecialLevi

variable {m : ℕ} {F : Type u} [Field F] {d : Fˣ} {α β : F}

/-- For `β ≠ 0` and `α² - d β² = 1`, the rotation `rot d α β` is the product of the
transvections `1 + x E_{mid, mid'}`, `1 + β E_{mid', mid}` and `1 + x E_{mid, mid'}` with
`x = (α - 1) / β`. -/
theorem rot_eq_transvection (hβ : β ≠ 0) (h : α ^ 2 - d * β ^ 2 = 1) :
    (rot d α β : Matrix (Coord m) (Coord m) F) =
      Matrix.transvection (mid m) (mid' m) ((α - 1) / β) *
        Matrix.transvection (mid' m) (mid m) β *
          Matrix.transvection (mid m) (mid' m) ((α - 1) / β) := by
  have hm := mid_ne_mid' m
  have hx : (α - 1) / β * β = α - 1 := div_mul_cancel₀ _ hβ
  generalize (α - 1) / β = x at hx ⊢
  have hx2 : (2 * x + x * β * x) * β = d * β * β := by
    linear_combination (x * β + α + 1) * hx + h
  have hx2' : 2 * x + x * β * x = d * β := mul_right_cancel₀ hβ hx2
  have hAA : Matrix.single (mid m) (mid' m) x * Matrix.single (mid m) (mid' m) x =
      (0 : Matrix (Coord m) (Coord m) F) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = mid m
    · subst hj
      simp [Matrix.single, hm.symm]
    · simp [Matrix.single, Ne.symm hj]
  simp only [Matrix.transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.single_mul_single_same, hAA, Matrix.mul_assoc, add_zero, zero_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.single, Matrix.of_apply, Matrix.one_apply]
  rcases bin_trichotomy i with rfl | rfl | hi <;> rcases bin_trichotomy j with rfl | rfl | hj
  · simp [rot, hm, hm.symm]
    linear_combination -hx
  · simp [rot, hm, hm.symm]
    linear_combination -hx2'
  · simp only [not_or] at hj
    simp [rot, hm, hm.symm, hj.1, hj.2, Ne.symm hj.1, Ne.symm hj.2]
  · simp [rot, hm, hm.symm]
  · simp [rot, hm, hm.symm]
    linear_combination -hx
  · simp only [not_or] at hj
    simp [rot, hm, hm.symm, hj.1, hj.2, Ne.symm hj.1, Ne.symm hj.2]
  · simp only [not_or] at hi
    simp [rot, hm, hm.symm, hi.1, hi.2, Ne.symm hi.1, Ne.symm hi.2]
  · simp only [not_or] at hi
    simp [rot, hm, hm.symm, hi.1, hi.2, Ne.symm hi.1, Ne.symm hi.2]
  · simp only [not_or] at hi hj
    simp [rot, hi.1, hi.2, Ne.symm hi.1, Ne.symm hi.2, hj.1, hj.2, Ne.symm hj.1, Ne.symm hj.2]

/-- A rotation `rot d α β` with `β ≠ 0` and `α² - d β² = 1` has determinant `1`. -/
theorem det_rot (hβ : β ≠ 0) (h : α ^ 2 - d * β ^ 2 = 1) :
    (rot d α β : Matrix (Coord m) (Coord m) F).det = 1 := by
  rw [rot_eq_transvection hβ h, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transvection_of_ne _ _ (mid_ne_mid' m),
    Matrix.det_transvection_of_ne _ _ (mid_ne_mid' m).symm, one_mul, one_mul]

variable [NeZero (2 : F)]

/-- When `d` is not a square, every rotation `rot d α β` with `β ≠ 0` and `α² - d β² = 1` lies
in `SO_{2m+2}` (`points m d`) and in the Levi factor of every standard parabolic there. -/
theorem rot_mem_specialLevi (hd : ¬∃ w : F, w ^ 2 = d.val) (h : α ^ 2 - d * β ^ 2 = 1)
    (hβ : β ≠ 0) (s : EvenOrthogonal.StandardFlag m d) :
    ∃ u : points m d, u ∈ (Aubert.General.conjugateSubgroup (basis s)
        ((SelfDualBlocks.shape (SplitBC.cutLabel .sp (cells s))).leviSubgroup F)).comap
          (points m d).subtype ∧
      ((u : GeneralLinear (SplitBC.size .sp (m + 1)) F) : Matrix (Coord m) (Coord m) F) =
        rot d α β := by
  have hmem : rotGL (m := m) d α β h ∈ points m d := by
    rw [points, Subgroup.mem_inf, UnitaryGroup.mem_ofForm_iff, MonoidHom.mem_ker]
    refine ⟨?_, ?_⟩
    · simp only [AlgHom.coe_id, Matrix.map_id]
      exact rot_isometry h
    · ext
      rw [Matrix.GeneralLinearGroup.val_det_apply]
      exact det_rot hβ h
  exact ⟨⟨rotGL d α β h, hmem⟩, rotGL_mem_levi h (wing_eq_none_of_not_sq hd s), rfl⟩

end SpecialLevi

section PadicSpecialLevi

open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

variable {m : ℕ}

/-- When `d` is not a square, the Levi factor of every standard parabolic
`EvenOrthogonal.MatrixModel.standardParabolic F s` of `SO_{2m+2}` contains a rotation of the
binary plane with `β ≠ 0`, namely `α = (1 + d) / (1 - d)`, `β = 2 / (1 - d)`. -/
theorem exists_rot_mem_standardM {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {d : F.Carrierˣ} (hd : ¬∃ w : F.Carrier, w ^ 2 = d.val)
    (s : EvenOrthogonal.StandardFlag m d) :
    ∃ (α β : F.Carrier) (u : points m d), α ^ 2 - d * β ^ 2 = 1 ∧ β ≠ 0 ∧
      u ∈ (standardParabolic F s).M ∧
      ((u : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier) :
        Matrix (Coord m) (Coord m) F.Carrier) = rot d α β := by
  have hd1 : (1 : F.Carrier) - d ≠ 0 := fun e => hd ⟨1, by linear_combination e⟩
  have h : ((1 + d) / (1 - d)) ^ 2 - d * (2 / (1 - d)) ^ 2 = (1 : F.Carrier) := by
    field_simp
    ring
  have hβ : (2 : F.Carrier) / (1 - d) ≠ 0 := div_ne_zero two_ne_zero hd1
  obtain ⟨u, hu, e⟩ := rot_mem_specialLevi hd h hβ s
  exact ⟨_, _, u, h, hβ, hu, e⟩

end PadicSpecialLevi

end EvenOrthogonalArthurMeasure

end Langlands.Endoscopy.GenericIntertwining
