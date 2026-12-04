import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Data.Fintype.Prod

/-! # Unitriangular matrices as products of root elements with restricted entries -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (transvection transvection_add transpose)

variable {m : ℕ} {R : Type*} [CommRing R]

/-- The positions above the diagonal at which a matrix has a nonzero entry. -/
private def upperSupport [DecidableEq R] (b : SpecialLinearGroup (Fin m) R) :
    Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ b p.1 p.2 ≠ 0

private theorem mem_upperSupport [DecidableEq R] (b : SpecialLinearGroup (Fin m) R)
    (x y : Fin m) : (x, y) ∈ upperSupport b ↔ x < y ∧ b x y ≠ 0 := by
  simp [upperSupport]

/-- Clearing the entry `(i, k)` of an upper unitriangular matrix by a row operation
changes no other entry when row `k` has no nonzero entry to the right of the diagonal. -/
private theorem transvection_mul_apply_clear (b : SpecialLinearGroup (Fin m) R)
    (hlow : ∀ i j : Fin m, j < i → b i j = 0) (hdiag : ∀ i : Fin m, b i i = 1)
    {i k : Fin m} (hik : i < k) (hrow : ∀ l : Fin m, k < l → b k l = 0) (x y : Fin m) :
    (transvection hik.ne (-b i k) * b) x y = if x = i ∧ y = k then 0 else b x y := by
  change (Matrix.transvection i k (-b i k) * (b : Matrix (Fin m) (Fin m) R)) x y = _
  by_cases hx : x = i
  · subst hx
    rw [Matrix.transvection_mul_apply_same]
    by_cases hy : y = k
    · subst hy
      rw [ite_eq_left ⟨rfl, rfl⟩]
      rw [hdiag]
      ring
    · rw [ite_eq_right (fun h => hy h.2)]
      have hky : b k y = 0 := by
        rcases lt_or_gt_of_ne hy with h | h
        · exact hlow k y h
        · exact hrow y h
      change b x y + -b x k * b k y = b x y
      rw [hky, mul_zero, add_zero]
  · rw [Matrix.transvection_mul_apply_of_ne i k x y hx, ite_eq_right (fun h => hx h.1)]

/-- A submonoid of `SL_m(R)` containing every upper root element with parameter in an
additive subgroup `J` contains every upper unitriangular matrix whose entries above the
diagonal lie in `J`. -/
theorem upperUnitriangular_mem_of_roots (J : AddSubgroup R)
    (S : Submonoid (SpecialLinearGroup (Fin m) R))
    (hS : ∀ (i j : Fin m) (hij : i < j), ∀ t ∈ J, transvection hij.ne t ∈ S)
    (b : SpecialLinearGroup (Fin m) R) (hlow : ∀ i j : Fin m, j < i → b i j = 0)
    (hdiag : ∀ i : Fin m, b i i = 1) (hJ : ∀ i j : Fin m, i < j → b i j ∈ J) : b ∈ S := by
  classical
  suffices h : ∀ N : ℕ, ∀ b : SpecialLinearGroup (Fin m) R, (upperSupport b).card = N →
      (∀ i j : Fin m, j < i → b i j = 0) → (∀ i : Fin m, b i i = 1) →
      (∀ i j : Fin m, i < j → b i j ∈ J) → b ∈ S from
    h _ b rfl hlow hdiag hJ
  intro N
  induction N with
  | zero =>
    intro b hN hlow hdiag _
    have hb : b = 1 := by
      ext x y
      change b x y = (1 : Matrix (Fin m) (Fin m) R) x y
      rcases lt_trichotomy x y with hxy | rfl | hxy
      · rw [Matrix.one_apply_ne hxy.ne]
        by_contra hne
        have hmem : (x, y) ∈ upperSupport b := (mem_upperSupport b x y).mpr ⟨hxy, hne⟩
        rw [Finset.card_eq_zero.mp hN] at hmem
        exact Finset.notMem_empty _ hmem
      · rw [hdiag, Matrix.one_apply_eq]
      · rw [hlow x y hxy, Matrix.one_apply_ne hxy.ne']
    rw [hb]
    exact S.one_mem
  | succ N ih =>
    intro b hN hlow hdiag hJ
    have hne : (upperSupport b).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (upperSupport b) (fun p => p.2) hne
    obtain ⟨i, k⟩ := p
    obtain ⟨hik, hbik⟩ := (mem_upperSupport b i k).mp hp
    have hrow (l : Fin m) (hkl : k < l) : b k l = 0 := by
      by_contra hbl
      have hmem : (k, l) ∈ upperSupport b := (mem_upperSupport b k l).mpr ⟨hkl, hbl⟩
      exact absurd (hmax _ hmem) (not_le.mpr hkl)
    let b' := transvection hik.ne (-b i k) * b
    have hentry := transvection_mul_apply_clear b hlow hdiag hik hrow
    have hsupp : upperSupport b' = (upperSupport b).erase (i, k) := by
      ext ⟨x, y⟩
      rw [Finset.mem_erase, mem_upperSupport, mem_upperSupport]
      rw [hentry]
      by_cases hxy : x = i ∧ y = k
      · rw [ite_eq_left hxy]
        obtain ⟨rfl, rfl⟩ := hxy
        simp
      · rw [ite_eq_right hxy]
        have hp' : (x, y) ≠ (i, k) := fun h => hxy (Prod.mk.inj h)
        simp [hp']
    have hcard : (upperSupport b').card = N := by
      rw [hsupp, Finset.card_erase_of_mem hp, hN, Nat.add_sub_cancel]
    have hb' : b' ∈ S := by
      refine ih b' hcard (fun x y hyx => ?_) (fun x => ?_) (fun x y hxy => ?_)
      · rw [hentry]
        split_ifs with h
        · rfl
        · exact hlow x y hyx
      · rw [hentry, ite_eq_right (fun h => hik.ne (h.1.symm.trans h.2)), hdiag]
      · rw [hentry]
        split_ifs with h
        · exact J.zero_mem
        · exact hJ x y hxy
    have hb : b = transvection hik.ne (b i k) * b' := by
      change b = transvection hik.ne (b i k) * (transvection hik.ne (-b i k) * b)
      rw [← mul_assoc, ← transvection_add, add_neg_cancel,
        Matrix.SpecialLinearGroup.transvection_coeff_zero, one_mul]
    rw [hb]
    exact S.mul_mem (hS i k hik _ (hJ i k hik)) hb'

/-- The transpose of a root element is the root element of the opposite root. -/
theorem transpose_transvection {i j : Fin m} (hij : i ≠ j) (t : R) :
    transpose (transvection hij t) = transvection hij.symm t := by
  ext k l
  simp only [Matrix.SpecialLinearGroup.coe_transpose, Matrix.SpecialLinearGroup.transvection_coe,
    Matrix.transpose_apply, Matrix.add_apply, Matrix.single_apply]
  rw [Matrix.one_apply, Matrix.one_apply]
  by_cases h : l = k
  · subst h
    simp [and_comm]
  · simp only [h, Ne.symm h, ite_false]
    by_cases hli : i = l
    · by_cases hkj : j = k
      · simp [hli, hkj]
      · simp [hkj]
    · simp [hli]

/-- The matrices whose transposes lie in a submonoid form a submonoid. -/
private def transposeSubmonoid (S : Submonoid (SpecialLinearGroup (Fin m) R)) :
    Submonoid (SpecialLinearGroup (Fin m) R) where
  carrier := {g | transpose g ∈ S}
  one_mem' := by
    change transpose 1 ∈ S
    convert S.one_mem using 1
    ext k l
    simp [Matrix.one_apply, eq_comm]
  mul_mem' {a b} ha hb := by
    change transpose (a * b) ∈ S
    convert S.mul_mem hb ha using 1
    apply Subtype.ext
    exact Matrix.transpose_mul _ _

/-- A submonoid of `SL_m(R)` containing every lower root element with parameter in an
additive subgroup `J` contains every lower unitriangular matrix whose entries below the
diagonal lie in `J`. -/
theorem lowerUnitriangular_mem_of_roots (J : AddSubgroup R)
    (S : Submonoid (SpecialLinearGroup (Fin m) R))
    (hS : ∀ (i j : Fin m) (hij : j < i), ∀ t ∈ J, transvection hij.ne' t ∈ S)
    (b : SpecialLinearGroup (Fin m) R) (hup : ∀ i j : Fin m, i < j → b i j = 0)
    (hdiag : ∀ i : Fin m, b i i = 1) (hJ : ∀ i j : Fin m, j < i → b i j ∈ J) : b ∈ S := by
  have h := upperUnitriangular_mem_of_roots J (transposeSubmonoid S)
    (fun i j hij t ht => by
      change transpose (transvection hij.ne t) ∈ S
      rw [transpose_transvection]
      exact hS j i hij t ht)
    (transpose b) (fun i j hij => hup j i hij) (fun i => hdiag i) (fun i j hij => hJ j i hij)
  change transpose (transpose b) ∈ S at h
  have hb : transpose (transpose b) = b := by ext; rfl
  rwa [hb] at h

end Langlands.KazhdanPatterson
