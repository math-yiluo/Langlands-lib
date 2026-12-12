import Langlands.Group.GL.CartanProof
import Langlands.Group.GL.UpperBruhatCells

/-! # Generators of the integral matrices that remain integral after a torus conjugation -/

noncomputable section

namespace Langlands.GeneralLinear.TorusConjugateIntegral

open Matrix Langlands.Conductor Langlands.GeneralLinear.Iwasawa

universe uF uΓ

variable {F : Type uF} [Field F] {Γ₀ : Type uΓ} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation F Γ₀) {m : ℕ}

/-! ### Elementary column and row operations -/

/-- The matrix `1 + ∑ᵢ wᵢ E_{i j}`; left multiplication adds `wᵢ` times row `j` to row `i`. -/
def colOp (j : Fin (m + 1)) (w : Fin (m + 1) → F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  1 + Matrix.of fun i p => if p = j then w i else 0

/-- The matrix `1 + ∑ₗ wₗ E_{j l}`; right multiplication adds `wₗ` times column `j` to
column `l`. -/
def rowOp (j : Fin (m + 1)) (w : Fin (m + 1) → F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  1 + Matrix.of fun p l => if p = j then w l else 0

theorem colOp_apply (j : Fin (m + 1)) (w : Fin (m + 1) → F) (i l : Fin (m + 1)) :
    colOp j w i l = (if i = l then 1 else 0) + (if l = j then w i else 0) := by
  simp [colOp, Matrix.one_apply]

theorem rowOp_apply (j : Fin (m + 1)) (w : Fin (m + 1) → F) (i l : Fin (m + 1)) :
    rowOp j w i l = (if i = l then 1 else 0) + (if i = j then w l else 0) := by
  simp [rowOp, Matrix.one_apply]

theorem colOp_mul_apply (j : Fin (m + 1)) (w : Fin (m + 1) → F)
    (k : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (i l : Fin (m + 1)) :
    (colOp j w * k) i l = k i l + w i * k j l := by
  rw [colOp, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
  simp [ite_mul]

theorem mul_rowOp_apply (j : Fin (m + 1)) (w : Fin (m + 1) → F)
    (k : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (i l : Fin (m + 1)) :
    (k * rowOp j w) i l = k i l + k i j * w l := by
  rw [rowOp, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
  simp [mul_ite]

theorem colOp_mul_colOp_neg (j : Fin (m + 1)) {w : Fin (m + 1) → F} (hw : w j = 0) :
    colOp j w * colOp j (-w) = 1 := by
  ext i l
  rw [colOp_mul_apply, colOp_apply, colOp_apply, Matrix.one_apply]
  by_cases hl : l = j
  · subst hl
    by_cases hi : i = l
    · subst hi; simp [hw]
    · simp [hi, hw]
  · simp [hl, Ne.symm hl]

theorem rowOp_mul_rowOp_neg (j : Fin (m + 1)) {w : Fin (m + 1) → F} (hw : w j = 0) :
    rowOp j w * rowOp j (-w) = 1 := by
  ext i l
  rw [mul_rowOp_apply, rowOp_apply, rowOp_apply, Matrix.one_apply]
  by_cases hi : i = j
  · subst hi
    by_cases hl : i = l
    · subst hl; simp [hw]
    · simp [hl, hw]
  · simp [hi]

/-- `colOp` as an invertible matrix. -/
def colOpGL (j : Fin (m + 1)) (w : Fin (m + 1) → F) (hw : w j = 0) :
    Matrix.GeneralLinearGroup (Fin (m + 1)) F :=
  ⟨colOp j w, colOp j (-w), colOp_mul_colOp_neg j hw,
    by simpa using colOp_mul_colOp_neg j (w := -w) (by simp [hw])⟩

/-- `rowOp` as an invertible matrix. -/
def rowOpGL (j : Fin (m + 1)) (w : Fin (m + 1) → F) (hw : w j = 0) :
    Matrix.GeneralLinearGroup (Fin (m + 1)) F :=
  ⟨rowOp j w, rowOp j (-w), rowOp_mul_rowOp_neg j hw,
    by simpa using rowOp_mul_rowOp_neg j (w := -w) (by simp [hw])⟩

theorem colOpGL_mem_upperUnipotent (j : Fin (m + 1)) (w : Fin (m + 1) → F) (hw : w j = 0)
    (hup : ∀ i, j < i → w i = 0) : colOpGL j w hw ∈ upperUnipotent (m + 1) F := by
  refine ⟨fun i l hli => ?_, fun i => ?_⟩
  · change colOp j w i l = 0
    rw [colOp_apply, ite_eq_right (ne_of_gt hli : i ≠ l)]
    split_ifs with h
    · subst h; rw [hup i hli, zero_add]
    · simp
  · change colOp j w i i = 1
    rw [colOp_apply, ite_eq_left rfl]
    split_ifs with h
    · subst h; rw [hw, add_zero]
    · simp

theorem colOpGL_mem_lowerUnipotent (j : Fin (m + 1)) (w : Fin (m + 1) → F) (hw : w j = 0)
    (hlow : ∀ i, i < j → w i = 0) : colOpGL j w hw ∈ lowerUnipotent (m + 1) F := by
  rw [mem_lowerUnipotent_iff]
  refine ⟨fun i l hil => ?_, fun i => ?_⟩
  · change colOp j w i l = 0
    rw [colOp_apply, ite_eq_right (ne_of_lt hil)]
    split_ifs with h
    · subst h; rw [hlow i hil, zero_add]
    · simp
  · change colOp j w i i = 1
    rw [colOp_apply, ite_eq_left rfl]
    split_ifs with h
    · subst h; rw [hw, add_zero]
    · simp

theorem rowOpGL_mem_lowerUnipotent (j : Fin (m + 1)) (w : Fin (m + 1) → F) (hw : w j = 0)
    (hlow : ∀ l, j < l → w l = 0) : rowOpGL j w hw ∈ lowerUnipotent (m + 1) F := by
  rw [mem_lowerUnipotent_iff]
  refine ⟨fun i l hil => ?_, fun i => ?_⟩
  · change rowOp j w i l = 0
    rw [rowOp_apply, ite_eq_right (ne_of_lt hil)]
    split_ifs with h
    · subst h; rw [hlow l hil, zero_add]
    · simp
  · change rowOp j w i i = 1
    rw [rowOp_apply, ite_eq_left rfl]
    split_ifs with h
    · subst h; rw [hw, add_zero]
    · simp

/-! ### Integrality -/

/-- An invertible matrix with integral entries and unit determinant is in the integral subgroup. -/
theorem mem_integralSubgroup_of_det (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F)
    (hg : ∀ i j, g i j ∈ v.integer) (hdet : v (g.val.det) = 1) :
    g ∈ integralSubgroup v.integer m := by
  rw [mem_integralSubgroup]
  refine ⟨hg, fun i j => ?_⟩
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine mul_mem ?_ (Cartan.det_mem_integer _ fun a b => ?_)
  · rw [Valuation.mem_integer_iff, map_inv₀, hdet, inv_one]
  · rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact hg a b

theorem mem_integralSubgroup_of_upperUnipotent {u : Matrix.GeneralLinearGroup (Fin (m + 1)) F}
    (hu : u ∈ upperUnipotent (m + 1) F) (hint : ∀ i j, u i j ∈ v.integer) :
    u ∈ integralSubgroup v.integer m := by
  refine mem_integralSubgroup_of_det v u hint ?_
  rw [Matrix.det_of_isUpperTriangular hu.1]
  simp [hu.2]

theorem mem_integralSubgroup_of_lowerUnipotent {u : Matrix.GeneralLinearGroup (Fin (m + 1)) F}
    (hu : u ∈ lowerUnipotent (m + 1) F) (hint : ∀ i j, u i j ∈ v.integer) :
    u ∈ integralSubgroup v.integer m := by
  rw [mem_lowerUnipotent_iff] at hu
  refine mem_integralSubgroup_of_det v u hint ?_
  rw [Matrix.det_of_isLowerTriangular u.val (fun i j hij => hu.1 i j hij)]
  simp [hu.2]

/-- Some entry of every column of an integral invertible matrix is a unit. -/
theorem exists_unit_entry {k : Matrix.GeneralLinearGroup (Fin (m + 1)) F}
    (hk : k ∈ integralSubgroup v.integer m) (j : Fin (m + 1)) : ∃ i, v (k i j) = 1 := by
  by_contra h
  push Not at h
  have hk' := (mem_integralSubgroup v.integer m k).1 hk
  have hlt : ∀ i, v (k i j) < 1 := fun i =>
    lt_of_le_of_ne ((Valuation.mem_integer_iff v _).1 (hk'.1 i j)) (h i)
  have h1 : (k⁻¹ * k) j j = 1 := by rw [inv_mul_cancel]; simp
  change (k⁻¹.val * k.val) j j = 1 at h1
  rw [Matrix.mul_apply] at h1
  have : v (∑ i, k⁻¹ j i * k i j) < 1 := by
    apply Valuation.map_sum_lt v one_ne_zero
    intro i _
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((Valuation.mem_integer_iff v _).1 (hk'.2 j i))) (hlt i)
  rw [h1, map_one] at this
  exact lt_irrefl _ this

/-! ### The subgroup -/

/-- The integral matrices `k` with `ϖ^{-f} k ϖ^f` integral. -/
def conjIntegral (ϖ : Fˣ) (f : Fin (m + 1) → ℤ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin (m + 1)) F) :=
  integralSubgroup v.integer m ⊓
    (integralSubgroup v.integer m).comap (MulAut.conj (torus ϖ f)⁻¹).toMonoidHom

theorem mem_conjIntegral {ϖ : Fˣ} {f : Fin (m + 1) → ℤ}
    (k : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    k ∈ conjIntegral v ϖ f ↔ k ∈ integralSubgroup v.integer m ∧
      (torus ϖ f)⁻¹ * k * torus ϖ f ∈ integralSubgroup v.integer m := by
  simp [conjIntegral, Subgroup.mem_inf, Subgroup.mem_comap]

theorem torus_conj_apply (ϖ : Fˣ) (f : Fin (m + 1) → ℤ)
    (k : Matrix.GeneralLinearGroup (Fin (m + 1)) F) (i l : Fin (m + 1)) :
    ((torus ϖ f)⁻¹ * k * torus ϖ f) i l = ((ϖ ^ f i)⁻¹ : Fˣ) * k i l * ((ϖ ^ f l : Fˣ) : F) := by
  rw [torus_inv, torus, diagonalUnits_mul_mul_apply]

variable {v}

theorem lowerUnipotent_mem_conjIntegral {ϖ : Fˣ} (hϖ : v (ϖ : F) ≤ 1) {f : Fin (m + 1) → ℤ}
    (hf : Antitone f) {y : Matrix.GeneralLinearGroup (Fin (m + 1)) F}
    (hy : y ∈ lowerUnipotent (m + 1) F) (hint : ∀ i j, y i j ∈ v.integer) :
    y ∈ conjIntegral v ϖ f := by
  have hpos : 0 < v (ϖ : F) := zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 ϖ.ne_zero)
  rw [mem_conjIntegral]
  refine ⟨mem_integralSubgroup_of_lowerUnipotent v hy hint, ?_⟩
  have hy' : (torus ϖ f)⁻¹ * y * torus ϖ f ∈ lowerUnipotent (m + 1) F := by
    rw [mem_lowerUnipotent_iff] at hy ⊢
    refine ⟨fun i l hil => ?_, fun i => ?_⟩
    · rw [torus_conj_apply, hy.1 i l hil, mul_zero, zero_mul]
    · rw [torus_conj_apply, hy.2 i, mul_one, Units.val_inv_eq_inv_val,
        inv_mul_cancel₀ (Units.ne_zero _)]
  refine mem_integralSubgroup_of_lowerUnipotent v hy' fun i l => ?_
  rw [torus_conj_apply]
  rcases lt_trichotomy i l with hil | rfl | hli
  · rw [(mem_lowerUnipotent_iff _ _ y).1 hy |>.1 i l hil, mul_zero, zero_mul]
    exact zero_mem _
  · rw [(mem_lowerUnipotent_iff _ _ y).1 hy |>.2 i, mul_one, Units.val_inv_eq_inv_val,
      inv_mul_cancel₀ (Units.ne_zero _)]
    exact one_mem _
  · rw [Valuation.mem_integer_iff, map_mul, map_mul, Units.val_inv_eq_inv_val,
      Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_inv₀, map_zpow₀, map_zpow₀,
      mul_comm, ← mul_assoc, ← div_eq_mul_inv, ← zpow_sub₀ hpos.ne']
    exact mul_le_one' (zpow_le_one₀ hpos hϖ (sub_nonneg.2 (hf hli.le)))
      ((Valuation.mem_integer_iff v _).1 (hint i l))

omit [LinearOrderedCommGroupWithZero Γ₀] in
/-- Diagonal matrices commute with the torus. -/
theorem torus_inv_mul_diagonalUnits_mul_torus (ϖ : Fˣ) (f : Fin (m + 1) → ℤ)
    (d : Fin (m + 1) → Fˣ) : (torus ϖ f)⁻¹ * diagonalUnits d * torus ϖ f = diagonalUnits d := by
  rw [torus, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  funext i
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [mul_right_comm, inv_mul_cancel, one_mul]

theorem diagonalUnits_mem_conjIntegral (ϖ : Fˣ) (f : Fin (m + 1) → ℤ) {d : Fin (m + 1) → Fˣ}
    (hd : ∀ i, v (d i : F) = 1) : diagonalUnits d ∈ conjIntegral v ϖ f := by
  rw [mem_conjIntegral]
  refine ⟨diagonalUnits_mem v d hd, ?_⟩
  rw [torus_inv_mul_diagonalUnits_mul_torus]
  exact diagonalUnits_mem v d hd

/-! ### Generation by elimination -/

theorem colOp_mem_integer {j : Fin (m + 1)} {w : Fin (m + 1) → F} (hw : ∀ p, w p ∈ v.integer)
    (p l : Fin (m + 1)) : colOp j w p l ∈ v.integer := by
  rw [colOp_apply]
  refine add_mem ?_ ?_
  · split_ifs
    · exact one_mem _
    · exact zero_mem _
  · split_ifs
    · exact hw p
    · exact zero_mem _

theorem rowOp_mem_integer {j : Fin (m + 1)} {w : Fin (m + 1) → F} (hw : ∀ p, w p ∈ v.integer)
    (p l : Fin (m + 1)) : rowOp j w p l ∈ v.integer := by
  rw [rowOp_apply]
  refine add_mem ?_ ?_
  · split_ifs
    · exact one_mem _
    · exact zero_mem _
  · split_ifs
    · exact hw l
    · exact zero_mem _

/-- The determinant of a matrix of the integral subgroup is a unit. -/
theorem valuation_det_eq_one {k : Matrix.GeneralLinearGroup (Fin (m + 1)) F}
    (hk : k ∈ integralSubgroup v.integer m) : v (k.val.det) = 1 := by
  have hk' := (mem_integralSubgroup v.integer m k).1 hk
  have h1 := (Valuation.mem_integer_iff v _).1 (Cartan.det_mem_integer _ hk'.1)
  have h2 := (Valuation.mem_integer_iff v _).1 (Cartan.det_mem_integer _ hk'.2)
  have h3 : v (k.val.det) * v ((k⁻¹).val.det) = 1 := by
    rw [← map_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.det_one, map_one]
  refine le_antisymm h1 (not_lt.1 fun h => ?_)
  have := lt_of_le_of_lt (mul_le_of_le_one_right' h2) h
  rw [h3] at this
  exact lt_irrefl _ this

/-- Membership in `conjIntegral` only needs integrality of the entries of the conjugate. -/
theorem mem_conjIntegral_of_entries {ϖ : Fˣ} {f : Fin (m + 1) → ℤ}
    {k : Matrix.GeneralLinearGroup (Fin (m + 1)) F} (hk : k ∈ integralSubgroup v.integer m)
    (hconj : ∀ i l, ((torus ϖ f)⁻¹ * k * torus ϖ f) i l ∈ v.integer) :
    k ∈ conjIntegral v ϖ f := by
  rw [mem_conjIntegral]
  refine ⟨hk, mem_integralSubgroup_of_det v _ hconj ?_⟩
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]
  exact valuation_det_eq_one hk

/-- The off-diagonal entries of `k` in the rows and the columns of index at least `t`
vanish. -/
def Cleared (t : ℕ) (k : Matrix.GeneralLinearGroup (Fin (m + 1)) F) : Prop :=
  ∀ i l : Fin (m + 1), i ≠ l → (t ≤ i.val ∨ t ≤ l.val) → k i l = 0

/-- An integral diagonal matrix is a diagonal matrix of units. -/
theorem mem_of_cleared_zero {S : Subgroup (Matrix.GeneralLinearGroup (Fin (m + 1)) F)}
    (hdiag : ∀ d : Fin (m + 1) → Fˣ, (∀ i, v (d i : F) = 1) → diagonalUnits d ∈ S)
    {k : Matrix.GeneralLinearGroup (Fin (m + 1)) F} (hk : k ∈ integralSubgroup v.integer m)
    (h0 : Cleared 0 k) : k ∈ S := by
  have hk' := (mem_integralSubgroup v.integer m k).1 hk
  have hdiagk : ∀ i, (k⁻¹ * k) i i = k⁻¹ i i * k i i := by
    intro i
    change (k⁻¹.val * k.val) i i = _
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro p _ hp
      rw [h0 p i hp (Or.inl (Nat.zero_le _)), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hunit : ∀ i, v (k i i) = 1 := by
    intro i
    have h1 : k⁻¹ i i * k i i = 1 := by
      rw [← hdiagk, inv_mul_cancel]
      simp
    have ha := (Valuation.mem_integer_iff v _).1 (hk'.1 i i)
    have hb := (Valuation.mem_integer_iff v _).1 (hk'.2 i i)
    refine le_antisymm ha (not_lt.1 fun h => ?_)
    have := lt_of_le_of_lt (mul_le_of_le_one_left' hb) h
    rw [← map_mul, h1, map_one] at this
    exact lt_irrefl _ this
  have hne : ∀ i, k i i ≠ 0 := fun i h => by
    have := hunit i
    rw [h, map_zero] at this
    exact zero_ne_one this
  have hkd : k = diagonalUnits fun i => Units.mk0 (k i i) (hne i) := by
    ext i l
    simp only [diagonalUnits_val, Matrix.diagonal_apply, Units.val_mk0]
    split_ifs with h
    · rw [h]
    · exact h0 i l h (Or.inl (Nat.zero_le _))
  rw [hkd]
  exact hdiag _ fun i => by simpa using hunit i

/-- A unit can be moved to the diagonal entry `j` by a lower unipotent integral matrix. -/
theorem exists_pivot {ϖ : Fˣ} (hϖ : v (ϖ : F) ≤ 1) {f : Fin (m + 1) → ℤ} (hf : Antitone f)
    {S : Subgroup (Matrix.GeneralLinearGroup (Fin (m + 1)) F)}
    (hlow : ∀ y ∈ lowerUnipotent (m + 1) F, (∀ i j, y i j ∈ v.integer) → y ∈ S)
    {k : Matrix.GeneralLinearGroup (Fin (m + 1)) F} (hk : k ∈ conjIntegral v ϖ f)
    (j : Fin (m + 1)) (hc : Cleared (j.val + 1) k) :
    ∃ y ∈ S, y ∈ conjIntegral v ϖ f ∧ Cleared (j.val + 1) (y * k) ∧ v ((y * k) j j) = 1 := by
  have hkK := ((mem_conjIntegral v k).1 hk).1
  have hkint := ((mem_integralSubgroup v.integer m k).1 hkK).1
  by_cases hjj : v (k j j) = 1
  · exact ⟨1, one_mem _, one_mem _, by simpa using hc, by simpa using hjj⟩
  obtain ⟨i, hi⟩ := exists_unit_entry v hkK j
  have hij : i < j := by
    rcases lt_trichotomy i j with h | h | h
    · exact h
    · rw [h] at hi
      exact absurd hi hjj
    · rw [hc i j (ne_of_gt h) (Or.inl (Fin.lt_def.1 h)), map_zero] at hi
      exact absurd hi zero_ne_one
  have hij' : i.val < j.val := Fin.lt_def.1 hij
  have hw : (Pi.single j (1 : F) : Fin (m + 1) → F) i = 0 := by simp [hij.ne]
  have hyL : colOpGL i (Pi.single j 1) hw ∈ lowerUnipotent (m + 1) F :=
    colOpGL_mem_lowerUnipotent i _ hw fun p hp => by simp [(hp.trans hij).ne]
  have hyint : ∀ p l, colOpGL i (Pi.single j (1 : F)) hw p l ∈ v.integer :=
    colOp_mem_integer fun p => by
      rw [Pi.single_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
  have hmul : ∀ p l, (colOpGL i (Pi.single j (1 : F)) hw * k) p l =
      k p l + (Pi.single j (1 : F) : Fin (m + 1) → F) p * k i l := fun p l =>
    colOp_mul_apply i _ k.val p l
  refine ⟨_, hlow _ hyL hyint, lowerUnipotent_mem_conjIntegral hϖ hf hyL hyint, ?_, ?_⟩
  · intro p l hpl hjpl
    rw [hmul, hc p l hpl hjpl]
    rcases hjpl with h | h
    · have hpj : p ≠ j := by
        intro h'
        rw [h'] at h
        omega
      rw [Pi.single_apply, ite_eq_right hpj, zero_mul, add_zero]
    · have hil : i ≠ l := by
        intro h'
        rw [h'] at hij'
        omega
      rw [hc i l hil (Or.inr h), mul_zero, add_zero]
  · rw [hmul, Pi.single_eq_same, one_mul, add_comm]
    have hlt : v (k j j) < v (k i j) := by
      rw [hi]
      exact lt_of_le_of_ne ((Valuation.mem_integer_iff v _).1 (hkint j j)) hjj
    rw [Valuation.map_add_eq_of_lt_left v hlt]
    exact hi

/-- Multipliers clearing column `j` above the pivot `k j j`. -/
def colClear (k : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (j : Fin (m + 1)) : Fin (m + 1) → F :=
  fun i => if i < j then -(k i j / k j j) else 0

/-- Multipliers clearing row `j` left of the pivot `k j j`. -/
def rowClear (k : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (j : Fin (m + 1)) : Fin (m + 1) → F :=
  fun l => if l < j then -(k j l / k j j) else 0

theorem colClear_self (k : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (j : Fin (m + 1)) :
    colClear k j j = 0 := by
  simp [colClear]

theorem rowClear_self (k : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (j : Fin (m + 1)) :
    rowClear k j j = 0 := by
  simp [rowClear]

/-- With a unit pivot at `(j, j)`, an upper unipotent matrix of `conjIntegral` on the left and a
lower unipotent integral matrix on the right clear row and column `j`. -/
theorem exists_clear {ϖ : Fˣ} (hϖ : v (ϖ : F) ≤ 1) {f : Fin (m + 1) → ℤ} (hf : Antitone f)
    {S : Subgroup (Matrix.GeneralLinearGroup (Fin (m + 1)) F)}
    (hlow : ∀ y ∈ lowerUnipotent (m + 1) F, (∀ i j, y i j ∈ v.integer) → y ∈ S)
    (hup : ∀ u ∈ upperUnipotent (m + 1) F, u ∈ conjIntegral v ϖ f → u ∈ S)
    {k : Matrix.GeneralLinearGroup (Fin (m + 1)) F} (hk : k ∈ conjIntegral v ϖ f)
    (j : Fin (m + 1)) (hc : Cleared (j.val + 1) k) (hjj : v (k j j) = 1) :
    ∃ u ∈ S, u ∈ conjIntegral v ϖ f ∧ ∃ y ∈ S, y ∈ conjIntegral v ϖ f ∧
      Cleared j.val (u * k * y) := by
  have hkK := ((mem_conjIntegral v k).1 hk).1
  have hkint := ((mem_integralSubgroup v.integer m k).1 hkK).1
  have hkc := ((mem_integralSubgroup v.integer m _).1 ((mem_conjIntegral v k).1 hk).2).1
  have hkjj : k j j ≠ 0 := fun h => by
    rw [h, map_zero] at hjj
    exact zero_ne_one hjj
  have hdiv : ∀ a ∈ v.integer, -(a / k j j) ∈ v.integer := fun a ha => by
    rw [Valuation.mem_integer_iff, Valuation.map_neg, map_div₀, hjj, div_one]
    exact ha
  have huU : colOpGL j (colClear k.val j) (colClear_self k.val j) ∈ upperUnipotent (m + 1) F :=
    colOpGL_mem_upperUnipotent j _ _ fun i hji => by simp [colClear, not_lt.2 hji.le]
  have hcolint : ∀ p, colClear k.val j p ∈ v.integer := fun p => by
    simp only [colClear]
    split_ifs
    · exact hdiv _ (hkint p j)
    · exact zero_mem _
  have huK : colOpGL j (colClear k.val j) (colClear_self k.val j) ∈ conjIntegral v ϖ f := by
    refine mem_conjIntegral_of_entries (mem_integralSubgroup_of_upperUnipotent v huU
      (colOp_mem_integer hcolint)) fun i l => ?_
    rw [torus_conj_apply]
    change (((ϖ ^ f i)⁻¹ : Fˣ) : F) * colOp j (colClear k.val j) i l * ((ϖ ^ f l : Fˣ) : F) ∈ _
    rw [colOp_apply, mul_add, add_mul]
    refine add_mem ?_ ?_
    · split_ifs with h
      · rw [h, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
        exact one_mem _
      · rw [mul_zero, zero_mul]
        exact zero_mem _
    · simp only [colClear]
      split_ifs with hl hi
      · rw [hl]
        have h1 := hkc i j
        rw [torus_conj_apply] at h1
        have h2 : (((ϖ ^ f i)⁻¹ : Fˣ) : F) * -(k i j / k j j) * ((ϖ ^ f j : Fˣ) : F) =
            -((((ϖ ^ f i)⁻¹ : Fˣ) : F) * k i j * ((ϖ ^ f j : Fˣ) : F) / k j j) := by ring
        rw [h2]
        exact hdiv _ h1
      · rw [mul_zero, zero_mul]
        exact zero_mem _
      · rw [mul_zero, zero_mul]
        exact zero_mem _
  have hyL : rowOpGL j (rowClear k.val j) (rowClear_self k.val j) ∈ lowerUnipotent (m + 1) F :=
    rowOpGL_mem_lowerUnipotent j _ _ fun l hjl => by simp [rowClear, not_lt.2 hjl.le]
  have hrowint : ∀ l, rowClear k.val j l ∈ v.integer := fun l => by
    simp only [rowClear]
    split_ifs
    · exact hdiv _ (hkint j l)
    · exact zero_mem _
  have hyint : ∀ p l, rowOpGL j (rowClear k.val j) (rowClear_self k.val j) p l ∈ v.integer :=
    rowOp_mem_integer hrowint
  refine ⟨_, hup _ huU huK, huK, _, hlow _ hyL hyint,
    lowerUnipotent_mem_conjIntegral hϖ hf hyL hyint, ?_⟩
  have hformula : ∀ p l, (colOpGL j (colClear k.val j) (colClear_self k.val j) * k *
      rowOpGL j (rowClear k.val j) (rowClear_self k.val j)) p l =
      (k p l + colClear k.val j p * k j l) +
        (k p j + colClear k.val j p * k j j) * rowClear k.val j l := fun p l => by
    change (colOp j (colClear k.val j) * k.val * rowOp j (rowClear k.val j)) p l = _
    rw [mul_rowOp_apply, colOp_mul_apply, colOp_mul_apply]
  intro p l hpl hjpl
  rw [hformula]
  rcases lt_trichotomy p j with hp | hp | hp
  · have hl : j ≤ l := by
      rw [Fin.le_def]
      rw [Fin.lt_def] at hp
      omega
    rcases hl.eq_or_lt with hl | hl
    · rw [← hl]
      simp only [colClear, rowClear, ite_eq_left hp, lt_irrefl, ite_false]
      field_simp
      ring
    · rw [hc p l hpl (Or.inr (Fin.lt_def.1 hl)), hc j l (ne_of_lt hl) (Or.inr (Fin.lt_def.1 hl))]
      simp [rowClear, not_lt.2 hl.le]
  · rw [hp] at hpl ⊢
    rcases lt_or_gt_of_ne (Ne.symm hpl) with hl | hl
    · simp only [colClear, rowClear, lt_irrefl, ite_false, ite_eq_left hl]
      field_simp
      ring
    · rw [hc j l hpl (Or.inr (Fin.lt_def.1 hl))]
      simp [colClear, rowClear, not_lt.2 hl.le]
  · rw [hc p l hpl (Or.inl (Fin.lt_def.1 hp)), hc p j (ne_of_gt hp) (Or.inl (Fin.lt_def.1 hp))]
    simp [colClear, not_lt.2 hp.le]

/-- **Generation.** For an antitone exponent `f` and `v ϖ ≤ 1`, the group of integral matrices
`k` with `ϖ^{-f} k ϖ^{f}` integral is generated by the integral lower unipotent matrices, the
diagonal matrices of units and its own upper unipotent elements. -/
theorem conjIntegral_le {ϖ : Fˣ} (hϖ : v (ϖ : F) ≤ 1) {f : Fin (m + 1) → ℤ} (hf : Antitone f)
    {S : Subgroup (Matrix.GeneralLinearGroup (Fin (m + 1)) F)}
    (hlow : ∀ y ∈ lowerUnipotent (m + 1) F, (∀ i j, y i j ∈ v.integer) → y ∈ S)
    (hdiag : ∀ d : Fin (m + 1) → Fˣ, (∀ i, v (d i : F) = 1) → diagonalUnits d ∈ S)
    (hup : ∀ u ∈ upperUnipotent (m + 1) F, u ∈ conjIntegral v ϖ f → u ∈ S) :
    conjIntegral v ϖ f ≤ S := by
  have key : ∀ t : ℕ, ∀ k ∈ conjIntegral v ϖ f, Cleared t k → k ∈ S := by
    intro t
    induction t with
    | zero =>
      intro k hk h0
      exact mem_of_cleared_zero hdiag ((mem_conjIntegral v k).1 hk).1 h0
    | succ t ih =>
      intro k hk hc
      by_cases ht : t < m + 1
      · obtain ⟨y, hyS, hyK, hyc, hyjj⟩ := exists_pivot hϖ hf hlow hk ⟨t, ht⟩ hc
        obtain ⟨u, huS, huK, z, hzS, hzK, hcl⟩ :=
          exists_clear hϖ hf hlow hup (mul_mem hyK hk) ⟨t, ht⟩ hyc hyjj
        have h1 := ih _ (mul_mem (mul_mem huK (mul_mem hyK hk)) hzK) hcl
        have h2 : k = y⁻¹ * (u⁻¹ * (u * (y * k) * z) * z⁻¹) := by group
        rw [h2]
        exact mul_mem (inv_mem hyS) (mul_mem (mul_mem (inv_mem huS) h1) (inv_mem hzS))
      · refine ih k hk fun i l _ h => absurd h ?_
        have := i.isLt
        have := l.isLt
        omega
  intro k hk
  refine key (m + 1) k hk fun i l _ h => absurd h ?_
  have := i.isLt
  have := l.isLt
  omega

/-- The inclusion of `conjIntegral v ϖ f` in the integral subgroup. -/
def conjIntegralIncl (ϖ : Fˣ) (f : Fin (m + 1) → ℤ) :
    conjIntegral v ϖ f →* integralSubgroup v.integer m :=
  Subgroup.inclusion inf_le_left

/-- The torus conjugation `k ↦ ϖ^{-f} k ϖ^f` from `conjIntegral v ϖ f` to the integral
subgroup. -/
def conjIntegralConj (ϖ : Fˣ) (f : Fin (m + 1) → ℤ) :
    conjIntegral v ϖ f →* integralSubgroup v.integer m where
  toFun k := ⟨(torus ϖ f)⁻¹ * k * torus ϖ f, ((mem_conjIntegral v k.val).1 k.2).2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' k l := Subtype.ext (by simp [mul_assoc])

@[simp] theorem conjIntegralIncl_val (ϖ : Fˣ) (f : Fin (m + 1) → ℤ) (k : conjIntegral v ϖ f) :
    ((conjIntegralIncl ϖ f k : integralSubgroup v.integer m) :
      Matrix.GeneralLinearGroup (Fin (m + 1)) F) = k :=
  rfl

@[simp] theorem conjIntegralConj_val (ϖ : Fˣ) (f : Fin (m + 1) → ℤ) (k : conjIntegral v ϖ f) :
    ((conjIntegralConj ϖ f k : integralSubgroup v.integer m) :
      Matrix.GeneralLinearGroup (Fin (m + 1)) F) = (torus ϖ f)⁻¹ * k * torus ϖ f :=
  rfl

/-- Permutation matrices are integral. -/
theorem permutation_mem_integralSubgroup (w : Equiv.Perm (Fin (m + 1))) :
    GeneralLinear.permutation (m + 1) F w ∈ integralSubgroup v.integer m := by
  have h01 : ∀ σ : Equiv.Perm (Fin (m + 1)), ∀ i j,
      GeneralLinear.permutation (m + 1) F σ i j ∈ v.integer := by
    intro σ i j
    rw [GeneralLinear.permutation_entry]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  rw [mem_integralSubgroup]
  refine ⟨h01 w, fun i j => ?_⟩
  rw [← map_inv]
  exact h01 w⁻¹ i j

end Langlands.GeneralLinear.TorusConjugateIntegral
