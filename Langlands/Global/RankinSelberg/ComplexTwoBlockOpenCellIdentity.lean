import Langlands.Global.RankinSelberg.ComplexTwoBlockUnipotentMeasure
import Langlands.Global.RankinSelberg.ComplexTwoBlockLeviIwasawa
import Langlands.Global.RankinSelberg.ComplexPlaceFunctionalEquationReduction

/-! # The long Weyl element on the open cell

With `w₀` the long Weyl element of `GL_N(ℂ)`, `N = r + t + 2`, and `diag(A, D) u'(X)` an upper
unipotent element in the block coordinates `(t + 1, r + 1)`,
`w₀ diag(A, D) u'(X) = diag(w_(r+1) D, w_(t+1) A) · w u'(X)`, with Shahidi's block Weyl
representative `w`. The generic character of `diag(A, D) u'(X)` is the product of the generic
characters of `A` and `D` and of `ψ(X_(t,0))`. -/

noncomputable section

open Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockOpenCellIdentity

open Langlands.GeneralLinear (weylLong weylLong_entry)
open Langlands.LocalFactor.Archimedean (complexScaledCharacter complexScaledCharacter_apply)
open Langlands.Global.CuspidalPairEisenstein (blockShape)
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (openCellWeyl openCellUnipotent)
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet.OpenCell
open ComplexTwoBlockLeviIwasawa
open ComplexTwoBlockUnipotentMeasure (blockElement blockElement_val columnsMatrix)

local notation "N" => GeneralLinear.upperUnipotent

variable {r t : ℕ}

theorem swapBlockEquiv_symm_of_lt {p : Fin (r + t + 2)} (h : (p : ℕ) < t + 1) :
    (swapBlockEquiv r t).symm p = Sum.inl ⟨p, h⟩ := by
  apply (swapBlockEquiv r t).injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (by simp)

theorem swapBlockEquiv_symm_of_le {p : Fin (r + t + 2)} (h : t + 1 ≤ (p : ℕ)) :
    (swapBlockEquiv r t).symm p = Sum.inr ⟨p - (t + 1), by have := p.isLt; omega⟩ := by
  apply (swapBlockEquiv r t).injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (by simp; omega)

/-! ### The long Weyl element -/

theorem weylLong_submatrix :
    ((weylLong (r + t + 2) ℂ : Langlands.GeneralLinear (r + t + 2) ℂ) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ).submatrix (blockEquiv r t)
          (swapBlockEquiv r t) =
      fromBlocks (0 : Matrix (Fin (r + 1)) (Fin (t + 1)) ℂ)
        ((weylLong (r + 1) ℂ : Langlands.GeneralLinear (r + 1) ℂ) :
          Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
        ((weylLong (t + 1) ℂ : Langlands.GeneralLinear (t + 1) ℂ) :
          Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ) 0 := by
  ext x y
  simp only [submatrix_apply]
  rcases x with i | i <;> rcases y with j | j
  · change weylLong (r + t + 2) ℂ _ _ = 0
    rw [weylLong_entry, ite_eq_right_iff]
    intro h
    exfalso
    have := congrArg Fin.val h
    simp [Fin.val_rev] at this
    omega
  · change weylLong (r + t + 2) ℂ _ _ = weylLong (r + 1) ℂ i j
    rw [weylLong_entry, weylLong_entry]
    congr 1
    apply propext
    simp only [Fin.ext_iff, Fin.val_rev, blockEquiv_inl_val, swapBlockEquiv_inr_val]
    omega
  · change weylLong (r + t + 2) ℂ _ _ = weylLong (t + 1) ℂ i j
    rw [weylLong_entry, weylLong_entry]
    congr 1
    apply propext
    simp only [Fin.ext_iff, Fin.val_rev, blockEquiv_inr_val, swapBlockEquiv_inl_val]
    omega
  · change weylLong (r + t + 2) ℂ _ _ = 0
    rw [weylLong_entry, ite_eq_right_iff]
    intro h
    exfalso
    have := congrArg Fin.val h
    simp [Fin.val_rev] at this
    omega

/-- `w₀ diag(A, D) u'(X) = diag(w_(r+1) D, w_(t+1) A) w u'(X)`. -/
theorem weylLong_mul_blockElement (A : N (t + 1) ℂ) (D : N (r + 1) ℂ)
    (X : Fin (r + 1) → Fin (t + 1) → ℂ) :
    weylLong (r + t + 2) ℂ * (blockElement r t A D X : Langlands.GeneralLinear (r + t + 2) ℂ) =
      (blockShape r t).leviEmbedding ℂ (leviOf (weylLong (r + 1) ℂ * D.val)
        (weylLong (t + 1) ℂ * A.val)) *
        (openCellWeyl ℂ r t * openCellUnipotent ℂ r t (columnsMatrix X)) := by
  apply Units.ext
  apply eq_of_submatrix_eq (blockEquiv r t) (swapBlockEquiv r t)
  rw [Units.val_mul, submatrix_mul _ _ _ (swapBlockEquiv r t) _ (swapBlockEquiv r t).bijective,
    weylLong_submatrix, blockElement_val, Units.val_mul,
    submatrix_mul _ _ _ (blockEquiv r t) _ (blockEquiv r t).bijective, leviOf_submatrix,
    openCell_submatrix, fromBlocks_multiply, fromBlocks_multiply]
  simp [Matrix.mul_assoc]

/-! ### Superdiagonal sums -/

/-- The superdiagonal sum of a matrix given in the block coordinates `(t + 1, r + 1)`. -/
theorem sum_superdiagonal_swap (P : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ)
    (Q : Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ) (R : Matrix (Fin (r + 1)) (Fin (t + 1)) ℂ)
    (S : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    ∑ i : Fin (r + t + 1),
        (fromBlocks P Q R S).submatrix (swapBlockEquiv r t).symm (swapBlockEquiv r t).symm
          i.castSucc i.succ =
      (∑ i : Fin t, P i.castSucc i.succ) + Q (Fin.last t) 0 +
        ∑ i : Fin r, S i.castSucc i.succ := by
  have hcast : r + t + 1 = t + 1 + r := by omega
  rw [← (finCongr hcast).symm.sum_comp, Fin.sum_univ_add, Fin.sum_univ_castSucc]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [submatrix_apply]
    rw [swapBlockEquiv_symm_of_lt (p := (((finCongr hcast).symm (Fin.castAdd r i.castSucc)).castSucc))
      (by simp), swapBlockEquiv_symm_of_lt (p := (((finCongr hcast).symm
        (Fin.castAdd r i.castSucc)).succ)) (by simp), fromBlocks_apply₁₁]
    congr 1
  · simp only [submatrix_apply]
    rw [swapBlockEquiv_symm_of_lt (p := (((finCongr hcast).symm (Fin.castAdd r (Fin.last t))).castSucc))
      (by simp), swapBlockEquiv_symm_of_le (p := (((finCongr hcast).symm
        (Fin.castAdd r (Fin.last t))).succ)) (by simp), fromBlocks_apply₁₂]
    congr 1; apply Fin.ext; simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [submatrix_apply]
    rw [swapBlockEquiv_symm_of_le (p := (((finCongr hcast).symm (Fin.natAdd (t + 1) i)).castSucc))
      (by simp), swapBlockEquiv_symm_of_le (p := (((finCongr hcast).symm
        (Fin.natAdd (t + 1) i)).succ)) (by simp; omega), fromBlocks_apply₂₂]
    congr 1 <;> apply Fin.ext <;> (simp; try omega)

theorem sum_superdiagonal_blockElement (A : N (t + 1) ℂ) (D : N (r + 1) ℂ)
    (X : Fin (r + 1) → Fin (t + 1) → ℂ) :
    ∑ i : Fin (r + t + 1), (blockElement r t A D X : Langlands.GeneralLinear (r + t + 2) ℂ)
        i.castSucc i.succ =
      (∑ i : Fin t, A.val i.castSucc i.succ) + X 0 (Fin.last t) +
        ∑ i : Fin r, D.val i.castSucc i.succ := by
  have h := blockElement_val A D X
  have hM : ((blockElement r t A D X : Langlands.GeneralLinear (r + t + 2) ℂ) :
      Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ) =
      (fromBlocks A.val.val (A.val.val * columnsMatrix X) 0 D.val.val).submatrix
        (swapBlockEquiv r t).symm (swapBlockEquiv r t).symm := by
    rw [← h, submatrix_submatrix]
    simp
  change ∑ i : Fin (r + t + 1), ((blockElement r t A D X : Langlands.GeneralLinear (r + t + 2) ℂ) :
    Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ) i.castSucc i.succ = _
  rw [hM, sum_superdiagonal_swap]
  congr 2
  rw [mul_apply, Finset.sum_eq_single (Fin.last t)]
  · have h1 : (A.val.val : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ) (Fin.last t) (Fin.last t) = 1 :=
      A.2.2 (Fin.last t)
    rw [h1, one_mul]
    rfl
  · intro k _ hk
    have hz : (A.val.val : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ) (Fin.last t) k = 0 :=
      A.2.1 (lt_of_le_of_ne (Fin.le_last k) hk)
    rw [hz, zero_mul]
  · simp

theorem sum_superdiagonal_openCellUnipotent (X : Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ) :
    ∑ i : Fin (r + t + 1), (openCellUnipotent ℂ r t X : Langlands.GeneralLinear (r + t + 2) ℂ)
        i.castSucc i.succ = X (Fin.last t) 0 := by
  rw [openCellUnipotent_val, sum_superdiagonal_swap]
  have h1 : ∀ i : Fin t, (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ) i.castSucc i.succ = 0 :=
    fun i => one_apply_ne (Fin.castSucc_lt_succ (i := i)).ne
  have h2 : ∀ i : Fin r, (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) i.castSucc i.succ = 0 :=
    fun i => one_apply_ne (Fin.castSucc_lt_succ (i := i)).ne
  simp [h1, h2]

/-! ### Characters -/

theorem complexScaledCharacter_neg (a : ℂˣ) (x : ℂ) :
    (complexScaledCharacter (-a)).complex x =
      starRingEnd ℂ ((complexScaledCharacter a).complex x) := by
  rw [HarmonicAnalysis.UnitaryAdditiveCharacter.complex_apply,
    HarmonicAnalysis.UnitaryAdditiveCharacter.complex_apply, ← Circle.coe_inv_eq_conj]
  have h : complexScaledCharacter (-a) x = complexScaledCharacter a (-x) := by
    rw [complexScaledCharacter_apply, complexScaledCharacter_apply, Units.val_neg, neg_mul,
      mul_neg]
  rw [h]
  exact congrArg _ (AddChar.map_neg_eq_inv (complexScaledCharacter a).toAddChar x)

theorem complexWhittakerCharacter_blockElement (a : ℂˣ) (A : N (t + 1) ℂ) (D : N (r + 1) ℂ)
    (X : Fin (r + 1) → Fin (t + 1) → ℂ) :
    complexWhittakerCharacter (r := r + t + 1) a
        (blockElement r t A D X : Langlands.GeneralLinear (r + t + 2) ℂ) =
      complexWhittakerCharacter a A.val * complexWhittakerCharacter a D.val *
        (complexScaledCharacter a).complex (X 0 (Fin.last t)) := by
  unfold complexWhittakerCharacter
  rw [sum_superdiagonal_blockElement, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  ring

end Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockOpenCellIdentity
