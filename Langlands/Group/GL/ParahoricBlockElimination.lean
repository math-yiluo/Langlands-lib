import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Block elimination for invertible matrices that are block upper triangular modulo the
maximal ideal

Over a local ring, an invertible matrix whose entries strictly below the diagonal blocks lie
in the maximal ideal is a product `L * D * U` of a lower block unitriangular matrix whose
entries below the diagonal blocks lie in the maximal ideal, a block diagonal matrix and an
upper block unitriangular matrix. The blocks are the fibres of a labelling `b` of the indices
by a linear order. This is the block form of the Iwahori factorization of a parahoric
subgroup of `GL_n` over the integers of a local field.
-/

set_option autoImplicit false

namespace Langlands.GeneralLinear

open Matrix

universe v t

variable {R : Type v} [CommRing R] [IsLocalRing R] {α : Type*} [LinearOrder α]

omit [IsLocalRing R] in
private theorem one_apply_subtype' {ι : Type*} [DecidableEq ι] {q : ι → Prop}
    (x y : {z // q z}) :
    (1 : Matrix {z // q z} {z // q z} R) x y = (1 : Matrix ι ι R) x.val y.val := by
  by_cases h : x = y
  · subst h
    simp
  · rw [one_apply_ne h, one_apply_ne (Subtype.val_injective.ne h)]

/-- Block `LDU` elimination for an invertible matrix over a local ring whose entries strictly
below the diagonal blocks lie in the maximal ideal. -/
theorem exists_blockLDU_of_isUnit_det :
    ∀ (N : ℕ) {ι : Type t} [Fintype ι] [DecidableEq ι], Fintype.card ι = N →
      ∀ (b : ι → α) (M : Matrix ι ι R), IsUnit M.det →
      (∀ x y, b y < b x → M x y ∈ IsLocalRing.maximalIdeal R) →
      ∃ L D U : Matrix ι ι R,
        (∀ x y, (b x < b y → L x y = 0) ∧ (b x = b y → L x y = (1 : Matrix ι ι R) x y) ∧
          (b y < b x → L x y ∈ IsLocalRing.maximalIdeal R)) ∧
        (∀ x y, b x ≠ b y → D x y = 0) ∧
        (∀ x y, (b y < b x → U x y = 0) ∧ (b x = b y → U x y = (1 : Matrix ι ι R) x y)) ∧
        M = L * D * U := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro ι _ _ hN b M hdet hM
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨1, 1, 1, fun x => isEmptyElim x, fun x => isEmptyElim x,
      fun x => isEmptyElim x, ?_⟩
    ext x
    exact isEmptyElim x
  obtain ⟨x₀, hx₀⟩ := Finite.exists_min b
  let p : ι → Prop := fun x => b x = b x₀
  let e : {x // p x} ⊕ {x // ¬p x} ≃ ι := Equiv.sumCompl p
  have he_inl : ∀ x : {x // p x}, e (Sum.inl x) = x.val := fun _ => rfl
  have he_inr : ∀ x : {x // ¬p x}, e (Sum.inr x) = x.val := fun _ => rfl
  have hbp : ∀ x : {x // p x}, b x.val = b x₀ := fun x => x.property
  have hbn : ∀ x : {x // ¬p x}, b x₀ < b x.val := fun x =>
    lt_of_le_of_ne (hx₀ _) (fun h => x.property h.symm)
  have hne : ∀ (x : {x // p x}) (y : {x // ¬p x}), x.val ≠ y.val := by
    intro x y h
    apply y.property
    rw [← h]
    exact x.property
  have h1lr : ∀ (x : {x // p x}) (y : {x // ¬p x}), (1 : Matrix ι ι R) x.val y.val = 0 :=
    fun x y => one_apply_ne (hne x y)
  have h1rl : ∀ (x : {x // ¬p x}) (y : {x // p x}), (1 : Matrix ι ι R) x.val y.val = 0 :=
    fun x y => one_apply_ne (hne y x).symm
  let M' := M.submatrix e e
  let A := M'.toBlocks₁₁
  let B₁ := M'.toBlocks₁₂
  let C := M'.toBlocks₂₁
  let D₁ := M'.toBlocks₂₂
  have hC : ∀ x y, C x y ∈ IsLocalRing.maximalIdeal R := fun x y =>
    hM x.val y.val (by rw [hbp y]; exact hbn x)
  have hM' : M' = fromBlocks A B₁ C D₁ := (fromBlocks_toBlocks M').symm
  have hdetM' : IsUnit M'.det := by
    rw [det_submatrix_equiv_self]
    exact hdet
  have hAunit : IsUnit A.det := by
    let φ := IsLocalRing.residue R
    have hC0 : C.map φ = 0 := by
      ext x y
      exact (IsLocalRing.residue_eq_zero_iff _).mpr (hC x y)
    have hmap : φ M'.det = φ A.det * φ D₁.det := by
      rw [hM', RingHom.map_det, RingHom.mapMatrix_apply, fromBlocks_map, hC0,
        det_fromBlocks_zero₂₁, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
        ← RingHom.map_det, ← RingHom.map_det]
    have hne0 : φ M'.det ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hdetM'
    rw [hmap] at hne0
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (left_ne_zero_of_mul hne0)
  let _ : Invertible A := invertibleOfIsUnitDet A hAunit
  let S := D₁ - C * ⅟A * B₁
  have hCA : ∀ x y, (C * ⅟A) x y ∈ IsLocalRing.maximalIdeal R := fun x y => by
    rw [mul_apply]
    exact Submodule.sum_mem _ fun z _ => Ideal.mul_mem_right _ _ (hC x z)
  have hSunit : IsUnit S.det := by
    have h := hdetM'
    rw [hM', det_fromBlocks₁₁] at h
    exact isUnit_of_mul_isUnit_right h
  have hS : ∀ x y, b y.val < b x.val → S x y ∈ IsLocalRing.maximalIdeal R := by
    intro x y hxy
    have hCAB : (C * ⅟A * B₁) x y ∈ IsLocalRing.maximalIdeal R := by
      rw [mul_apply]
      exact Submodule.sum_mem _ fun z _ => Ideal.mul_mem_right _ _ (hCA x z)
    exact Ideal.sub_mem _ (hM x.val y.val hxy) hCAB
  have hcard : Fintype.card {x // ¬p x} < N := by
    rw [← hN]
    exact Fintype.card_subtype_lt (p := fun x => ¬p x) (x := x₀) (by simp [p])
  obtain ⟨L₂, D₂, U₂, hL₂, hD₂, hU₂, hS₂⟩ :=
    ih _ hcard rfl (fun x => b x.val) S hSunit hS
  have hfac : fromBlocks A B₁ C D₁ =
      fromBlocks 1 0 (C * ⅟A) L₂ * fromBlocks A 0 0 D₂ * fromBlocks 1 (⅟A * B₁) 0 U₂ := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add, Matrix.invOf_mul_cancel_right, Matrix.mul_invOf_cancel_left, ← hS₂]
    congr 1
    simp only [S, Matrix.mul_assoc]
    abel
  have hMM : M = M'.submatrix e.symm e.symm := by
    ext x y
    simp [M']
  refine ⟨(fromBlocks 1 0 (C * ⅟A) L₂).submatrix e.symm e.symm,
    (fromBlocks A 0 0 D₂).submatrix e.symm e.symm,
    (fromBlocks 1 (⅟A * B₁) 0 U₂).submatrix e.symm e.symm, ?_, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨u, rfl⟩ := e.surjective x
    obtain ⟨v, rfl⟩ := e.surjective y
    rw [submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
    rcases u with u | u <;> rcases v with v | v
    · rw [fromBlocks_apply₁₁, he_inl, he_inl, one_apply_subtype', hbp u, hbp v]
      exact ⟨fun h => absurd h (lt_irrefl _), fun _ => rfl,
        fun h => absurd h (lt_irrefl _)⟩
    · rw [fromBlocks_apply₁₂, he_inl, he_inr, h1lr u v]
      exact ⟨fun _ => rfl, fun _ => rfl, fun _ => Ideal.zero_mem _⟩
    · rw [fromBlocks_apply₂₁, he_inr, he_inl, h1rl u v, hbp v]
      exact ⟨fun h => absurd h (not_lt.mpr (hbn u).le), fun h => absurd h (hbn u).ne',
        fun _ => hCA u v⟩
    · rw [fromBlocks_apply₂₂, he_inr, he_inr]
      have h := hL₂ u v
      rw [one_apply_subtype'] at h
      exact h
  · intro x y
    obtain ⟨u, rfl⟩ := e.surjective x
    obtain ⟨v, rfl⟩ := e.surjective y
    rw [submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
    rcases u with u | u <;> rcases v with v | v
    · rw [fromBlocks_apply₁₁, he_inl, he_inl, hbp u, hbp v]
      exact fun h => absurd rfl h
    · rw [fromBlocks_apply₁₂]
      exact fun _ => rfl
    · rw [fromBlocks_apply₂₁]
      exact fun _ => rfl
    · rw [fromBlocks_apply₂₂, he_inr, he_inr]
      exact hD₂ u v
  · intro x y
    obtain ⟨u, rfl⟩ := e.surjective x
    obtain ⟨v, rfl⟩ := e.surjective y
    rw [submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
    rcases u with u | u <;> rcases v with v | v
    · rw [fromBlocks_apply₁₁, he_inl, he_inl, one_apply_subtype', hbp u, hbp v]
      exact ⟨fun h => absurd h (lt_irrefl _), fun _ => rfl⟩
    · rw [fromBlocks_apply₁₂, he_inl, he_inr, h1lr u v, hbp u]
      exact ⟨fun h => absurd h (not_lt.mpr (hbn v).le), fun h => absurd h (hbn v).ne⟩
    · rw [fromBlocks_apply₂₁, he_inr, he_inl, h1rl u v]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rw [fromBlocks_apply₂₂, he_inr, he_inr]
      have h := hU₂ u v
      rw [one_apply_subtype'] at h
      exact h
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, ← hfac, ← hM']
    exact hMM

end Langlands.GeneralLinear
