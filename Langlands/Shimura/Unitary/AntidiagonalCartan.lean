import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.GroupTheory.Perm.Support

/-! # Diagonal reduction for the standard antidiagonal form over a valued field -/

noncomputable section

open Matrix
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Shimura.AntidiagonalCartan

variable {F Γ ι : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
variable [Fintype ι] [DecidableEq ι]

/-- The antidiagonal adjoint in coordinates indexed by a reversing permutation `r`. -/
def adjoint (r : Equiv.Perm ι) (c : F →+* F) (X : Matrix ι ι F) : Matrix ι ι F :=
  of fun i j => c (X (r j) (r i))

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem adjoint_apply (r : Equiv.Perm ι) (c : F →+* F) (X : Matrix ι ι F) (i j : ι) :
    adjoint r c X i j = c (X (r j) (r i)) := rfl

variable {r : Equiv.Perm ι} {c : F →+* F} {v : Valuation F Γ}

omit [DecidableEq ι] in
private theorem adjoint_mul (X Y : Matrix ι ι F) :
    adjoint r c (X * Y) = adjoint r c Y * adjoint r c X := by
  ext i j
  simp only [adjoint_apply, Matrix.mul_apply, map_sum, map_mul]
  simpa only [mul_comm] using
    (r.bijective.sum_comp (fun k => c (X (r j) k) * c (Y k (r i)))).symm

omit [Fintype ι] [DecidableEq ι] in
private theorem adjoint_adjoint (hr : ∀ i, r (r i) = i) (hc : ∀ x, c (c x) = x)
    (X : Matrix ι ι F) : adjoint r c (adjoint r c X) = X := by
  ext i j
  simp only [adjoint_apply, hc, hr]

omit [Fintype ι] [DecidableEq ι] in
private theorem adjoint_transpose (X : Matrix ι ι F) :
    adjoint r c Xᵀ = (adjoint r c X)ᵀ := rfl

private theorem mul_eq_smul_one_flip {X Y : Matrix ι ι F} {μ : F} (hμ : μ ≠ 0)
    (h : X * Y = μ • 1) : Y * X = μ • 1 := by
  have h₁ : X * (μ⁻¹ • Y) = 1 := by
    rw [Matrix.mul_smul, h, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have h₂ := mul_eq_one_comm.mp h₁
  simpa only [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hμ, one_smul] using
    congrArg (fun M : Matrix ι ι F => μ • M) h₂

private theorem transpose_similitude {X : Matrix ι ι F} {μ : F} (hμ : μ ≠ 0)
    (h : X * adjoint r c X = μ • 1) : Xᵀ * adjoint r c Xᵀ = μ • 1 := by
  simpa only [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one,
    adjoint_transpose] using congrArg Matrix.transpose (mul_eq_smul_one_flip hμ h)

/-- Integral matrices preserving the form, with inverse given by the antidiagonal adjoint. -/
def IntegralIsometry (v : Valuation F Γ) (r : Equiv.Perm ι) (c : F →+* F)
    (X : Matrix ι ι F) : Prop :=
  (∀ i j, v (X i j) ≤ 1) ∧ X * adjoint r c X = 1

private theorem isometry_one : IntegralIsometry v r c (1 : Matrix ι ι F) := by
  have h : adjoint r c (1 : Matrix ι ι F) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne (r.injective.ne (Ne.symm hij))]
  refine ⟨fun i j => ?_, by rw [h, mul_one]⟩
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private theorem IntegralIsometry.mul {X Y : Matrix ι ι F} (hX : IntegralIsometry v r c X)
    (hY : IntegralIsometry v r c Y) : IntegralIsometry v r c (X * Y) := by
  refine ⟨fun i j => ?_, ?_⟩
  · rw [Matrix.mul_apply]
    apply v.map_sum_le
    intro k _
    rw [map_mul]
    exact mul_le_of_le_one_of_le (hX.1 i k) (hY.1 k j)
  · rw [adjoint_mul, mul_assoc, ← mul_assoc Y, hY.2, one_mul, hX.2]

private theorem IntegralIsometry.transpose {X : Matrix ι ι F}
    (hX : IntegralIsometry v r c X) : IntegralIsometry v r c Xᵀ := by
  refine ⟨fun i j => hX.1 j i, ?_⟩
  simpa only [one_smul] using transpose_similitude (μ := (1 : F)) one_ne_zero
    (by simpa only [one_smul] using hX.2)

private theorem IntegralIsometry.adjoint_mem (hr : ∀ i, r (r i) = i) (hc : ∀ x, c (c x) = x)
    (hv : ∀ x, v x ≤ 1 → v (c x) ≤ 1) {X : Matrix ι ι F} (hX : IntegralIsometry v r c X) :
    IntegralIsometry v r c (adjoint r c X) :=
  ⟨fun i j => hv _ (hX.1 (r j) (r i)), by rw [adjoint_adjoint hr hc, mul_eq_one_comm.mp hX.2]⟩

private theorem IntegralIsometry.mul_similitude {X Y : Matrix ι ι F} {μ : F}
    (hX : IntegralIsometry v r c X) (hY : Y * adjoint r c Y = μ • 1) :
    (X * Y) * adjoint r c (X * Y) = μ • 1 := by
  rw [adjoint_mul, mul_assoc, ← mul_assoc Y, hY, Matrix.smul_mul, one_mul, Matrix.mul_smul, hX.2]

private theorem IntegralIsometry.similitude_mul {X Y : Matrix ι ι F} {μ : F}
    (hX : IntegralIsometry v r c X) (hY : Y * adjoint r c Y = μ • 1) :
    (Y * X) * adjoint r c (Y * X) = μ • 1 := by
  rw [adjoint_mul, mul_assoc, ← mul_assoc X, hX.2, one_mul, hY]

/-- All off-diagonal entries involving an index outside `s` vanish. -/
private def OffDiagonalOn (s : Finset ι) (X : Matrix ι ι F) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → (i ∉ s ∨ j ∉ s) → X i j = 0

private theorem OffDiagonalOn.mul {s : Finset ι} {X Y : Matrix ι ι F}
    (hX : OffDiagonalOn s X) (hY : OffDiagonalOn s Y) : OffDiagonalOn s (X * Y) := by
  intro i j hij hs
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases hs with hi | hj
  · by_cases hik : i = k
    · subst k
      rw [hY hij (.inl hi), mul_zero]
    · rw [hX hik (.inl hi), zero_mul]
  · by_cases hkj : k = j
    · subst k
      rw [hX hij (.inr hj), zero_mul]
    · rw [hY hkj (.inr hj), mul_zero]

omit [Fintype ι] [DecidableEq ι] in
private theorem OffDiagonalOn.transpose {s : Finset ι} {X : Matrix ι ι F}
    (hX : OffDiagonalOn s X) : OffDiagonalOn s Xᵀ :=
  fun _ _ hij hs => hX hij.symm hs.symm

omit [Fintype ι] [DecidableEq ι] in
private theorem OffDiagonalOn.adjoint {s : Finset ι} {X : Matrix ι ι F}
    (hs : ∀ i, r i ∈ s ↔ i ∈ s) (hX : OffDiagonalOn s X) : OffDiagonalOn s (adjoint r c X) := by
  intro i j hij hout
  rw [adjoint_apply, hX (r.injective.ne (Ne.symm hij)) (by simpa only [hs] using hout.symm), map_zero]

private theorem val_conj (hc : ∀ x, c (c x) = x) (hv : ∀ x, v x ≤ 1 → v (c x) ≤ 1)
    (x : F) : v (c x) = v x := by
  have he : v.IsEquiv (v.comap c) := Valuation.isEquiv_of_val_le_one fun x =>
    ⟨hv x, fun h => by simpa only [hc] using hv (c x) h⟩
  have hle (x y : F) : v x ≤ v y ↔ v (c x) ≤ v (c y) := he x y
  rcases le_total (v x) (v (c x)) with h | h
  · exact le_antisymm (by simpa only [hc] using (hle _ _).mp h) h
  · exact le_antisymm h (by simpa only [hc] using (hle _ _).mp h)

/-- The coordinate pairing is conjugate linear in the first variable. -/
private def pairing (r : Equiv.Perm ι) (c : F →+* F) (x y : ι → F) : F :=
  ∑ k, c (x (r k)) * y k

omit [DecidableEq ι] in
private theorem pairing_flip (hr : ∀ i, r (r i) = i) (hc : ∀ x, c (c x) = x)
    (x y : ι → F) : pairing r c y x = c (pairing r c x y) := by
  simp only [pairing, map_sum, map_mul, hc]
  simpa only [hr, mul_comm] using
    (r.bijective.sum_comp (fun k => c (y (r k)) * x k)).symm

omit [DecidableEq ι] in
private theorem pairing_add_right (x y z : ι → F) :
    pairing r c x (y + z) = pairing r c x y + pairing r c x z := by
  simp only [pairing, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [DecidableEq ι] in
private theorem pairing_smul_right (x y : ι → F) (a : F) :
    pairing r c x (a • y) = a * pairing r c x y := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

private theorem pairing_single_right (x : ι → F) (j : ι) :
    pairing r c x (Pi.single j 1) = c (x (r j)) := by
  simp [pairing, Pi.single_apply]

omit [DecidableEq ι] in
private theorem pairing_col {X : Matrix ι ι F} (hr : ∀ i, r (r i) = i) (i j : ι) :
    pairing r c (fun k => X k i) (fun k => X k j) = (adjoint r c X * X) (r i) j := by
  simp only [pairing, Matrix.mul_apply, adjoint_apply, hr]

/-- Complete an integral isotropic vector with coordinate `1` at `f` to the `f`-column
of an integral isometry. The remaining columns differ from coordinate vectors only at `r f`. -/
private theorem exists_isometry_col (hr : ∀ i, r (r i) = i) (hc : ∀ x, c (c x) = x)
    (hv : ∀ x, v x ≤ 1 → v (c x) ≤ 1) {s : Finset ι} (hs : ∀ i, r i ∈ s ↔ i ∈ s)
    {f : ι} (hfs : f ∈ s) (hf : r f ≠ f) (w : ι → F) (hwf : w f = 1)
    (hw : ∀ i, v (w i) ≤ 1) (hws : ∀ i ∉ s, w i = 0) (hiso : pairing r c w w = 0) :
    ∃ U : Matrix ι ι F, IntegralIsometry v r c U ∧ OffDiagonalOn s U ∧
      (∀ i, U i f = w i) ∧ (∀ i, U i (r f) = (1 : Matrix ι ι F) i (r f)) := by
  let d : ι → F := fun j => if j = r f then 0 else -c (w (r j))
  let col : ι → ι → F := fun j => if j = f then w else Pi.single j 1 + d j • Pi.single (r f) 1
  let U : Matrix ι ι F := of fun i j => col j i
  have hd (j : ι) : v (d j) ≤ 1 := by
    by_cases h : j = r f <;> simp [d, h, v.map_neg, hv _ (hw (r j))]
  have hd0 (j : ι) (hj : j ∉ s) : d j = 0 := by
    have e := hws (r j) (mt (hs j).mp hj)
    simp [d, e]
  have hcol_f : col f = w := by simp [col]
  have hcol_ne (j : ι) (hj : j ≠ f) : col j = Pi.single j 1 + d j • Pi.single (r f) 1 := by
    simp [col, hj]
  have hpair_f (j : ι) : pairing r c (col f) (col j) = (1 : Matrix ι ι F) (r f) j := by
    by_cases hj : j = f
    · subst j
      rw [hcol_f, hiso, Matrix.one_apply_ne hf]
    · rw [hcol_f, hcol_ne j hj, pairing_add_right, pairing_smul_right,
        pairing_single_right, pairing_single_right, hr, hwf, map_one, mul_one]
      by_cases e : j = r f
      · subst j
        simp [d, hr, hwf]
      · rw [Matrix.one_apply_ne (Ne.symm e)]
        simp [d, e]
  have hpair_ne (i j : ι) (hi : i ≠ f) (hj : j ≠ f) :
      pairing r c (col i) (col j) = (1 : Matrix ι ι F) (r i) j := by
    have hfirst : col j (r i) = (1 : Matrix ι ι F) (r i) j := by
      simp [hcol_ne j hj, Pi.single_apply, r.injective.ne hi, Matrix.one_apply]
    have hsecond : col j f = 0 := by
      simp [hcol_ne j hj, hj.symm, hf.symm]
    rw [pairing_flip hr hc (col j) (col i), hcol_ne i hi, pairing_add_right, pairing_smul_right,
      pairing_single_right, pairing_single_right, hr, hfirst, hsecond]
    by_cases hij : r i = j <;> simp [Matrix.one_apply, hij]
  have hu : adjoint r c U * U = 1 := by
    ext i j
    have e : (adjoint r c U * U) i j = pairing r c (col (r i)) (col j) := by
      have h := pairing_col (c := c) (X := U) hr (r i) j
      rw [hr i] at h
      exact h.symm
    rw [e]
    by_cases hi : r i = f
    · rw [hi, hpair_f, ← hi, hr]
    · by_cases hj : j = f
      · subst j
        rw [pairing_flip hr hc (col f) (col (r i)), hpair_f]
        simp [Matrix.one_apply, r.injective.eq_iff, eq_comm, apply_ite c]
      · have h := hpair_ne (r i) j hi hj
        rw [hr i] at h
        exact h
  refine ⟨U, ⟨fun i j => ?_, mul_eq_one_comm.mp hu⟩, ?_, fun i => congrFun hcol_f i, ?_⟩
  · change v (col j i) ≤ 1
    by_cases hj : j = f
    · simpa only [hj, hcol_f] using hw i
    · rw [hcol_ne j hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hir : i = r f
      · subst i
        by_cases hjr : j = r f
        · subst j
          simp [d]
        · simpa [Pi.single_apply, Ne.symm hjr] using hd j
      · by_cases hij : i = j
        · subst j
          simp [hir]
        · simp [hir, hij]
  · intro i j hij hout
    change col j i = 0
    by_cases hj : j = f
    · rw [hj, hcol_f]
      exact hws i (hout.resolve_right (fun h => h (hj ▸ hfs)))
    · rw [hcol_ne j hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases hout with hi | hj'
      · have hir := ne_of_mem_of_not_mem ((hs f).mpr hfs) hi
        simp [hij, hir.symm]
      · simp [Pi.single_apply, hij, hd0 _ hj']
  · intro i
    change col (r f) i = _
    simp [hcol_ne _ hf, d, Pi.single_apply, Matrix.one_apply]

private theorem val_mul_lt {γ : Γ} (hγ : 0 < γ) {x y : F} (hx : v x < γ) (hy : v y ≤ γ) :
    v (x * y) < γ * γ := by
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left hy zero_le).trans_lt (mul_lt_mul_of_pos_right hx hγ)

/-- In an isotropic vector, a coordinate at the unique fixed index cannot dominate
all the coordinates at paired indices. -/
private theorem isotropic_lt (hr : ∀ i, r (r i) = i) (hc : ∀ x, c (c x) = x)
    (hv : ∀ x, v x ≤ 1 → v (c x) ≤ 1) (hfixed : ∀ i j, r i = i → r j = j → i = j)
    {w : ι → F} (hw : pairing r c w w = 0) {γ : Γ} (hγ : 0 < γ)
    (hsmall : ∀ i, r i ≠ i → v (w i) < γ) (i : ι) : v (w i) < γ := by
  by_cases hi : r i = i
  · by_contra! h
    have hmain : γ * γ ≤ v (c (w (r i)) * w i) := by
      rw [hi, map_mul, val_conj hc hv]
      exact mul_le_mul' h h
    have he := v.map_sum_eq_of_lt (s := Finset.univ) (f := fun k => c (w (r k)) * w k)
      (Finset.mem_univ i) (by
        intro k hk
        have hki : k ≠ i := by simpa using hk
        have hkr : r k ≠ k := fun e => hki (hfixed k i e hi)
        have hrk : r (r k) ≠ r k := by rw [hr]; exact hkr.symm
        apply lt_of_lt_of_le _ hmain
        refine val_mul_lt hγ ?_ (hsmall k hkr).le
        rw [val_conj hc hv]
        exact hsmall (r k) hrk)
    change v (pairing r c w w) = _ at he
    rw [hw, map_zero] at he
    exact (not_le_of_gt (mul_pos hγ hγ)) (hmain.trans_eq he.symm)
  · exact hsmall i hi

/-- A submatrix on a reversal-stable set with at least two indices has a
maximal-valuation entry whose row and column both belong to pairs. -/
private theorem exists_paired_pivot (hr : ∀ i, r (r i) = i) (hc : ∀ x, c (c x) = x)
    (hv : ∀ x, v x ≤ 1 → v (c x) ≤ 1) (hfixed : ∀ i j, r i = i → r j = j → i = j)
    {s : Finset ι} (hs : ∀ i, r i ∈ s ↔ i ∈ s) (hcard : 1 < s.card)
    {X : Matrix ι ι F} (hsX : OffDiagonalOn s X) {μ : F} (hμ : μ ≠ 0)
    (hX : X * adjoint r c X = μ • 1) :
    ∃ i ∈ s, ∃ j ∈ s, r i ≠ i ∧ r j ≠ j ∧ X i j ≠ 0 ∧
      ∀ k ∈ s, ∀ l ∈ s, v (X k l) ≤ v (X i j) := by
  have hsne := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)
  obtain ⟨⟨a, b⟩, hab, hmax⟩ :=
    Finset.exists_max_image (s ×ˢ s) (fun p => v (X p.1 p.2)) (hsne.product hsne)
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  let γ := v (X a b)
  have hbound (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) : v (X i j) ≤ γ :=
    hmax (i, j) (Finset.mem_product.mpr ⟨hi, hj⟩)
  have hg (i : ι) : pairing r c (fun k => X (r i) k) (fun k => X i k) = μ := by
    have h := congrArg (fun M : Matrix ι ι F => M i i) hX
    simpa only [Matrix.mul_apply, adjoint_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, pairing, mul_comm] using h
  have hγ : 0 < γ := by
    by_contra! h
    have hrow (k : ι) : X a k = 0 := by
      by_cases hk : k ∈ s
      · exact (v.zero_iff).mp (le_antisymm ((hbound a ha k hk).trans h) zero_le)
      · exact hsX (ne_of_mem_of_not_mem ha hk) (.inr hk)
    have he := hg a
    simp [pairing, hrow] at he
    exact hμ he.symm
  by_contra h
  have hpaired (i : ι) (hi : i ∈ s) (hir : r i ≠ i) (j : ι) (hjr : r j ≠ j) :
      v (X i j) < γ := by
    by_cases hj : j ∈ s
    · have hnot : ¬γ ≤ v (X i j) := by
        intro hge
        have hn : X i j ≠ 0 := v.ne_zero_iff.mp (ne_of_gt (hγ.trans_le hge))
        exact h ⟨i, hi, j, hj, hir, hjr, hn, fun k hk l hl => (hbound k hk l hl).trans hge⟩
      exact lt_of_not_ge hnot
    · rw [hsX (ne_of_mem_of_not_mem hi hj) (.inr hj), map_zero]
      exact hγ
  have hrow (i : ι) (hi : i ∈ s) (hir : r i ≠ i) (j : ι) : v (X i j) < γ := by
    apply isotropic_lt hr hc hv hfixed _ hγ (fun j hj => hpaired i hi hir j hj) j
    have he := congrArg (fun M : Matrix ι ι F => M i (r i)) hX
    simpa only [Matrix.mul_apply, adjoint_apply, hr, Matrix.smul_apply,
      Matrix.one_apply_ne hir.symm, smul_zero, pairing, mul_comm] using he
  have hcol (j : ι) (hj : j ∈ s) (hjr : r j ≠ j) (i : ι) : v (X i j) < γ := by
    refine isotropic_lt hr hc hv hfixed (w := fun k => X k j) ?_ hγ (fun i hir => ?_) i
    · rw [pairing_col hr, mul_eq_smul_one_flip hμ hX, Matrix.smul_apply, Matrix.one_apply_ne hjr,
        smul_zero]
    · by_cases hi : i ∈ s
      · exact hpaired i hi hir j hjr
      · rw [hsX (ne_of_mem_of_not_mem hj hi).symm (.inl hi), map_zero]
        exact hγ
  have haf : r a = a := by
    by_contra han
    exact (lt_irrefl γ) (hrow a ha han b)
  have hbf : r b = b := by
    by_contra hbn
    exact (lt_irrefl γ) (hcol b hb hbn a)
  have hab' := hfixed a b haf hbf
  subst b
  have hμeq : v μ = γ * γ := by
    rw [← hg a]
    have he := v.map_sum_eq_of_lt (s := Finset.univ)
      (f := fun k => c (X (r a) (r k)) * X a k) (Finset.mem_univ a) (by
        intro k hk
        have hka : k ≠ a := by simpa using hk
        have hl (l : ι) (hla : l ≠ a) : v (X a l) < γ := by
          by_cases hls : l ∈ s
          · exact hcol l hls (fun h => hla (hfixed l a h haf)) a
          · rw [hsX hla.symm (.inr hls), map_zero]
            exact hγ
        have hrka : r k ≠ a := by rw [← haf]; exact r.injective.ne hka
        simp only [haf, map_mul, val_conj hc hv]
        exact (mul_le_mul_of_nonneg_left (hl k hka).le zero_le).trans_lt
          (mul_lt_mul_of_pos_right (hl (r k) hrka) hγ))
    simpa only [pairing, haf, map_mul, val_conj hc hv, γ] using he
  obtain ⟨i, hi, hir⟩ : ∃ i ∈ s, r i ≠ i := by
    by_contra! hnone
    exact hcard.not_ge (Finset.card_le_one.mpr (fun k hk l hl => hfixed k l (hnone k hk) (hnone l hl)))
  have hμlt : v μ < γ * γ := by
    rw [← hg i]
    apply v.map_sum_lt' (mul_pos hγ hγ)
    intro k _
    refine val_mul_lt hγ ?_ (hrow i hi hir k).le
    rw [val_conj hc hv]
    exact hrow (r i) ((hs i).mpr hi) (by rw [hr]; exact hir.symm) (r k)
  rw [hμeq] at hμlt
  exact hμlt.false

omit [Fintype ι] in
private theorem exists_paired_perm (hr : ∀ i, r (r i) = i) {s : Finset ι}
    (hs : ∀ i, r i ∈ s ↔ i ∈ s) {f j : ι} (hfs : f ∈ s) (hjs : j ∈ s)
    (hf : r f ≠ f) (hj : r j ≠ j) :
    ∃ e : Equiv.Perm ι, e f = j ∧ (∀ k, e (r k) = r (e k)) ∧ ∀ k ∉ s, e k = k := by
  have hrfs := (hs f).mpr hfs
  have hrjs := (hs j).mpr hjs
  by_cases hfj : f = j
  · subst j
    exact ⟨Equiv.refl _, rfl, fun _ => rfl, fun _ _ => rfl⟩
  by_cases hrfj : r f = j
  · subst j
    refine ⟨Equiv.swap f (r f), Equiv.swap_apply_left _ _, ?_, ?_⟩
    · intro k
      rw [← r.injective.swap_apply f (r f) k, hr, Equiv.swap_comm (r f) f]
    · intro k hk
      exact Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hfs hk).symm
        (ne_of_mem_of_not_mem hrfs hk).symm
  have hfrj : f ≠ r j := fun h => hrfj (by rw [h, hr])
  let e₁ := Equiv.swap f j
  let e₂ := Equiv.swap (r f) (r j)
  have hcomm : Commute e₁ e₂ := Equiv.Perm.Disjoint.commute
    (Equiv.Perm.disjoint_swap_swap (by
      simp [hfj, hf.symm, hfrj, Ne.symm hrfj, hj.symm, r.injective.ne hfj]))
  refine ⟨e₁.trans e₂, ?_, ?_, ?_⟩
  · change e₂ (e₁ f) = j
    rw [show e₁ f = j from Equiv.swap_apply_left _ _]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hrfj) hj.symm
  · intro k
    change e₂ (e₁ (r k)) = r (e₂ (e₁ k))
    have h : e₂ (e₁ (r k)) = e₁ (e₂ (r k)) :=
      congrArg (fun e : Equiv.Perm ι => e (r k)) hcomm.eq.symm
    rw [h, ← r.injective.swap_apply (r f) (r j) (e₁ k), hr, hr]
    congr 1
    exact r.injective.swap_apply f j k
  · intro k hk
    change e₂ (e₁ k) = k
    rw [show e₁ k = k from Equiv.swap_apply_of_ne_of_ne
      (ne_of_mem_of_not_mem hfs hk).symm (ne_of_mem_of_not_mem hjs hk).symm]
    exact Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hrfs hk).symm
      (ne_of_mem_of_not_mem hrjs hk).symm

private theorem perm_isometry (e : Equiv.Perm ι) (he : ∀ k, e (r k) = r (e k))
    {s : Finset ι} (hfix : ∀ k ∉ s, e k = k) :
    IntegralIsometry v r c ((e⁻¹).permMatrix F) ∧ OffDiagonalOn s ((e⁻¹).permMatrix F) := by
  let P : Matrix ι ι F := (e⁻¹).permMatrix F
  have hP (i j : ι) : P i j = if i = e j then 1 else 0 := by
    simp [P, Equiv.eq_symm_apply, eq_comm]
  have hadj : adjoint r c P = Pᵀ := by
    ext i j
    simp only [adjoint_apply, Matrix.transpose_apply, hP, he, r.injective.eq_iff,
      apply_ite c, map_one, map_zero]
  refine ⟨⟨fun i j => ?_, ?_⟩, ?_⟩
  · change v (P i j) ≤ 1
    rw [hP]
    split <;> simp
  · change P * adjoint r c P = 1
    rw [hadj]
    simp only [P, Matrix.transpose_permMatrix, inv_inv]
    rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  · intro i j hij h
    change P i j = 0
    rw [hP, ite_eq_right]
    rcases h with hi | hj
    · rw [← hfix i hi]
      exact e.injective.ne hij
    · rw [hfix j hj]
      exact hij

/-- Clear a paired column by multiplying on the left by an integral isometry
whose row at the pivot index is the corresponding identity row. -/
private theorem clear_column (hr : ∀ i, r (r i) = i) (hc : ∀ x, c (c x) = x)
    (hv : ∀ x, v x ≤ 1 → v (c x) ≤ 1) {s : Finset ι} (hs : ∀ i, r i ∈ s ↔ i ∈ s)
    {f : ι} (hfs : f ∈ s) (hf : r f ≠ f) {X : Matrix ι ι F} (hsX : OffDiagonalOn s X)
    {μ : F} (hμ : μ ≠ 0) (hX : X * adjoint r c X = μ • 1)
    (ha : X f f ≠ 0) (hmax : ∀ i, v (X i f) ≤ v (X f f)) :
    ∃ A : Matrix ι ι F, IntegralIsometry v r c A ∧ OffDiagonalOn s A ∧
      (∀ j, A f j = (1 : Matrix ι ι F) f j) ∧
      (∀ i, (A * X) i f = X f f * (1 : Matrix ι ι F) i f) := by
  let a := X f f
  let col : ι → F := fun i => X i f
  let w : ι → F := a⁻¹ • col
  have hw (i : ι) : w i = X i f / a := by
    change a⁻¹ * X i f = X i f / a
    rw [div_eq_mul_inv, mul_comm]
  have hwf : w f = 1 := by rw [hw, div_self ha]
  have hint (i : ι) : v (w i) ≤ 1 := by
    rw [hw, v.map_div, div_le_one₀ (v.pos_iff.mpr ha)]
    exact hmax i
  have hws (i : ι) (hi : i ∉ s) : w i = 0 := by
    rw [hw, hsX (ne_of_mem_of_not_mem hfs hi).symm (.inl hi), zero_div]
  have hcol : pairing r c col col = 0 := by
    change pairing r c (fun i => X i f) (fun i => X i f) = 0
    rw [pairing_col hr, mul_eq_smul_one_flip hμ hX, Matrix.smul_apply, Matrix.one_apply_ne hf,
      smul_zero]
  have hiso : pairing r c w w = 0 := by
    change pairing r c (a⁻¹ • col) (a⁻¹ • col) = 0
    rw [pairing_smul_right, pairing_flip hr hc col (a⁻¹ • col),
      pairing_smul_right, hcol, mul_zero, map_zero, mul_zero]
  obtain ⟨U, hU, hsU, hUf, hUr⟩ := exists_isometry_col hr hc hv hs hfs hf w hwf hint hws hiso
  let A := adjoint r c U
  have hAU : A * U = 1 := mul_eq_one_comm.mp hU.2
  refine ⟨A, hU.adjoint_mem hr hc hv, hsU.adjoint hs, ?_, ?_⟩
  · intro j
    change c (U (r j) (r f)) = _
    rw [hUr]
    simp [Matrix.one_apply, r.injective.eq_iff, eq_comm, apply_ite c]
  · intro i
    have he (k : ι) : X k f = a * U k f := by
      rw [hUf, hw, mul_div_left_comm, div_self (show a ≠ 0 from ha), mul_one]
    calc
      (A * X) i f = ∑ k, A i k * (a * U k f) := by
        simp only [Matrix.mul_apply, he]
      _ = a * (A * U) i f := by simp only [Matrix.mul_apply, Finset.mul_sum, mul_left_comm]
      _ = _ := by rw [hAU]

private theorem mul_row_eq_of_row_one {A X : Matrix ι ι F} {f : ι}
    (h : ∀ j, A f j = (1 : Matrix ι ι F) f j) (j : ι) : (A * X) f j = X f j := by
  conv_rhs => rw [← one_mul X]
  simp only [Matrix.mul_apply, h]

private theorem mul_col_eq_of_col_one {X B : Matrix ι ι F} {f : ι}
    (h : ∀ i, B i f = (1 : Matrix ι ι F) i f) (i : ι) : (X * B) i f = X i f := by
  conv_rhs => rw [← mul_one X]
  simp only [Matrix.mul_apply, h]

private theorem partner_col_zero (hr : ∀ i, r (r i) = i) {X : Matrix ι ι F} {μ a : F}
    (hX : X * adjoint r c X = μ • 1) (ha : a ≠ 0) {f : ι}
    (hrow : ∀ j, X f j = a * (1 : Matrix ι ι F) f j) {i : ι} (hi : i ≠ r f) :
    X i (r f) = 0 := by
  have hzero : (X * adjoint r c X) i (r f) = 0 := by
    rw [hX, Matrix.smul_apply, Matrix.one_apply_ne hi, smul_zero]
  rw [Matrix.mul_apply, Finset.sum_eq_single (r f)] at hzero
  · have h : X i (r f) * c a = 0 := by
      simpa only [adjoint_apply, hr, hrow f, Matrix.one_apply_eq, mul_one] using hzero
    exact (mul_eq_zero.mp h).resolve_right ((map_ne_zero c).mpr ha)
  · intro k _ hkr
    have hfk : f ≠ r k := fun he => hkr (by rw [he, hr])
    simp [adjoint_apply, hr, hrow, Matrix.one_apply_ne hfk]
  · simp

/-- Diagonal reduction of a similitude by integral isometries on both sides.
The reversing permutation has order dividing two and at most one fixed index. -/
def AntidiagonalCartanStatement (v : Valuation F Γ) (r : Equiv.Perm ι) (c : F →+* F) : Prop :=
  (∀ i, r (r i) = i) → (∀ i j, r i = i → r j = j → i = j) →
  (∀ x, c (c x) = x) → (∀ x, v x ≤ 1 → v (c x) ≤ 1) →
  ∀ (X : Matrix ι ι F) (μ : F), μ ≠ 0 → X * adjoint r c X = μ • 1 →
    ∃ A B : Matrix ι ι F, IntegralIsometry v r c A ∧ IntegralIsometry v r c B ∧
      (A * X * B).IsDiag

theorem antidiagonalCartan : AntidiagonalCartanStatement v r c := by
  intro hr hfixed hc hv X μ hμ hX
  suffices reduce : ∀ s : Finset ι, (∀ i, r i ∈ s ↔ i ∈ s) →
      ∀ Y : Matrix ι ι F, OffDiagonalOn s Y → Y * adjoint r c Y = μ • 1 →
        ∃ A B : Matrix ι ι F, IntegralIsometry v r c A ∧ IntegralIsometry v r c B ∧
          (A * Y * B).IsDiag by
    exact reduce Finset.univ (fun _ => by simp) X (fun _ _ _ h => by simp at h) hX
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs Y hsY hY
    by_cases hcard : s.card ≤ 1
    · refine ⟨1, 1, isometry_one, isometry_one, ?_⟩
      rw [one_mul, mul_one]
      intro i j hij
      apply hsY hij
      by_contra! h
      exact hij (Finset.card_le_one.mp hcard i h.1 j h.2)
    obtain ⟨f, hfs, j, hjs, hf, hj, hne, hmax⟩ :=
      exists_paired_pivot hr hc hv hfixed hs (lt_of_not_ge hcard) hsY hμ hY
    obtain ⟨e, he, hecomm, hefix⟩ := exists_paired_perm hr hs hfs hjs hf hj
    let P : Matrix ι ι F := (e⁻¹).permMatrix F
    obtain ⟨hP, hsP⟩ := perm_isometry (v := v) (c := c) e hecomm hefix
    let M := Y * P
    have hM : M * adjoint r c M = μ • 1 := hP.similitude_mul hY
    have hsM : OffDiagonalOn s M := hsY.mul hsP
    have heM (k l : ι) : M k l = Y k (e l) := by
      have h : Y * P = Y.submatrix id e := PEquiv.mul_toMatrix_toPEquiv Y e.symm
      exact congrArg (fun Q : Matrix ι ι F => Q k l) h
    have hpivot : M f f = Y f j := by rw [heM, he]
    have hneM : M f f ≠ 0 := by rwa [hpivot]
    have hcolM (i : ι) : v (M i f) ≤ v (M f f) := by
      by_cases hi : i ∈ s
      · rw [heM, he, hpivot]
        exact hmax i hi j hjs
      · rw [hsM (ne_of_mem_of_not_mem hfs hi).symm (.inl hi), map_zero]
        exact zero_le
    have hrowM (i : ι) : v (M f i) ≤ v (M f f) := by
      by_cases hi : i ∈ s
      · have hai : e i ∈ s := by
          by_contra h
          have h' : e i = i := e.injective (hefix _ h)
          exact h (h'.symm ▸ hi)
        rw [heM, hpivot]
        exact hmax f hfs (e i) hai
      · rw [hsM (ne_of_mem_of_not_mem hfs hi) (.inr hi), map_zero]
        exact zero_le
    obtain ⟨A, hA, hsA, hArow, hAcol⟩ := clear_column hr hc hv hs hfs hf hsM hμ hM hneM hcolM
    let W := A * M
    have hW : W * adjoint r c W = μ • 1 := hA.mul_similitude hM
    have hsW : OffDiagonalOn s W := hsA.mul hsM
    have hWrow (i : ι) : W f i = M f i := mul_row_eq_of_row_one hArow i
    obtain ⟨V, hV, hsV, hVrow, hVcol⟩ := clear_column hr hc hv hs hfs hf hsW.transpose hμ
      (transpose_similitude hμ hW) (by rwa [Matrix.transpose_apply, hWrow])
      (fun i => by simpa only [Matrix.transpose_apply, hWrow] using hrowM i)
    let Z := W * Vᵀ
    have hZ : Z * adjoint r c Z = μ • 1 := hV.transpose.similitude_mul hW
    have hsZ : OffDiagonalOn s Z := hsW.mul hsV.transpose
    have hZrow (i : ι) : Z f i = M f f * (1 : Matrix ι ι F) f i := by
      have h : Zᵀ = V * Wᵀ := by simp [Z]
      calc
        Z f i = Zᵀ i f := rfl
        _ = W f f * (1 : Matrix ι ι F) i f := by rw [h, hVcol, Matrix.transpose_apply]
        _ = _ := by rw [hWrow]; simp [Matrix.one_apply, eq_comm]
    have hZcol (i : ι) : Z i f = M f f * (1 : Matrix ι ι F) i f := by
      have h (k : ι) : Vᵀ k f = (1 : Matrix ι ι F) k f := by
        simpa [Matrix.one_apply, eq_comm] using hVrow k
      exact (mul_col_eq_of_col_one h i).trans (hAcol i)
    have hZpcol {i : ι} (hi : i ≠ r f) : Z i (r f) = 0 :=
      partner_col_zero hr hZ hneM hZrow hi
    have hZprow {i : ι} (hi : i ≠ r f) : Z (r f) i = 0 :=
      partner_col_zero hr (transpose_similitude hμ hZ) hneM
        (fun j => by simpa [Matrix.one_apply, eq_comm] using hZcol j) hi
    let t := (s.erase f).erase (r f)
    have ht : t ⊂ s :=
      Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) (Finset.erase_ssubset hfs)
    have htr (i : ι) : r i ∈ t ↔ i ∈ t := by
      have h : r i = f ↔ i = r f := ⟨fun e => by rw [← e, hr], fun e => by rw [e, hr]⟩
      simp only [t, Finset.mem_erase, ne_eq, r.injective.eq_iff, h, hs]
      tauto
    have htZ : OffDiagonalOn t Z := by
      have hout (i : ι) : i ∉ t → i = f ∨ i = r f ∨ i ∉ s := by
        simp only [t, Finset.mem_erase]
        tauto
      intro i k hik hik'
      rcases hik' with hi | hk
      · rcases hout i hi with rfl | rfl | his
        · rw [hZrow, Matrix.one_apply_ne hik, mul_zero]
        · exact hZprow hik.symm
        · exact hsZ hik (.inl his)
      · rcases hout k hk with rfl | rfl | hks
        · rw [hZcol, Matrix.one_apply_ne hik, mul_zero]
        · exact hZpcol hik
        · exact hsZ hik (.inr hks)
    obtain ⟨C, D, hC, hD, hdiag⟩ := ih t ht htr Z htZ hZ
    refine ⟨C * A, P * Vᵀ * D, hC.mul hA, (hP.mul hV.transpose).mul hD, ?_⟩
    simpa only [Z, W, M, mul_assoc] using hdiag

end Langlands.Shimura.AntidiagonalCartan
