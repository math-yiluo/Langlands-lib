import Langlands.LinearAlgebra.HermitianSignNormalForm
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.Matrix.Block

/-! # Congruence of Hermitian forms supported on an involution of the blocks -/

noncomputable section

open Matrix
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Sesquilinear

variable {α : Type*} [Fintype α] [DecidableEq α] {W : α → Type*}
  [∀ a, Fintype (W a)] [∀ a, DecidableEq (W a)]

local notation "I" => (Σ a, W a)
local notation "M" => Matrix I I ℂ

/-- The rectangular block at two summands of a dependent sum. -/
def sigmaMatrixBlock (H : M) (a b : α) : Matrix (W a) (W b) ℂ :=
  H.submatrix (Sigma.mk a) (Sigma.mk b)

local notation "block" => sigmaMatrixBlock

@[simp] theorem sigmaMatrixBlock_apply (H : M) (a b : α) (i : W a) (j : W b) :
    block H a b i j = H ⟨a, i⟩ ⟨b, j⟩ := rfl

@[simp] theorem sigmaMatrixBlock_conjTranspose (H : M) (a b : α) :
    block Hᴴ a b = (block H b a)ᴴ := rfl

@[simp] theorem sigmaMatrixBlock_one (a : α) : block (1 : M) a a = 1 := by
  ext i j
  simp [Matrix.one_apply]

private theorem sigmaMatrixBlock_mul_blockDiagonal (A : M)
    (B : ∀ a, Matrix (W a) (W a) ℂ) (a b : α) :
    block (A * blockDiagonal' B) a b = block A a b * B b := by
  ext i j
  simp only [sigmaMatrixBlock_apply, Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Fintype.sum_eq_single b]
  · simp
  · intro c hc
    exact Finset.sum_eq_zero fun k _ => by rw [Matrix.blockDiagonal'_apply_ne _ _ _ hc, mul_zero]

private theorem sigmaMatrixBlock_blockDiagonal_mul (A : ∀ a, Matrix (W a) (W a) ℂ)
    (B : M) (a b : α) :
    block (blockDiagonal' A * B) a b = A a * block B a b := by
  ext i j
  simp only [sigmaMatrixBlock_apply, Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Fintype.sum_eq_single a]
  · simp
  · intro c hc
    exact Finset.sum_eq_zero fun k _ => by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hc.symm, zero_mul]

private theorem sigmaMatrixBlock_isUnit_of_rowSupport (H : Mˣ) (a : α)
    (hH : ∀ b, a ≠ b → block H.val a b = 0) : IsUnit (block H.val a a) := by
  have he : block H.val a a * block (H⁻¹ : Mˣ).val a a = 1 := by
    rw [← sigmaMatrixBlock_one (W := W) a, ← H.mul_inv]
    ext i j
    simp only [sigmaMatrixBlock_apply, Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma]
    rw [Fintype.sum_eq_single a]
    intro b hb
    refine Finset.sum_eq_zero fun k _ => ?_
    have h : H.val ⟨a, i⟩ ⟨b, k⟩ = 0 := by
      have h' := congrArg (fun A : Matrix (W a) (W b) ℂ => A i k) (hH b hb.symm)
      simpa only [sigmaMatrixBlock_apply, Matrix.zero_apply] using h'
    rw [h, zero_mul]
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr fun h => by simp [h] at hd)

private def blockProjector (a : α) : M :=
  Matrix.diagonal fun i => if i.1 = a then 1 else 0

private theorem mul_blockProjector_eq (p : α ≃ α) (H : M)
    (hH : ∀ a b, a ≠ p b → block H a b = 0) (b : α) :
    H * blockProjector b = blockProjector (p b) * H := by
  ext ⟨a, i⟩ ⟨c, j⟩
  rw [blockProjector, blockProjector, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : a = p c
  · subst a
    by_cases h : c = b <;> simp [h, p.injective.eq_iff]
  · have he := congrArg (fun A : Matrix (W a) (W c) ℂ => A i j) (hH a c h)
    simp only [sigmaMatrixBlock_apply, Matrix.zero_apply] at he
    simp only [he, zero_mul, mul_zero]

private theorem inv_mul_block_of_same_support (p : α ≃ α) (H H₀ : Mˣ)
    (hH : ∀ a b, a ≠ p b → block H.val a b = 0)
    (hH₀ : ∀ a b, a ≠ p b → block H₀.val a b = 0) :
    let K := H⁻¹ * H₀
    ∀ a b, a ≠ b → block K.val a b = 0 := by
  intro K a b hab
  have hK : H.val * K.val = H₀.val := congrArg Units.val (mul_inv_cancel_left H H₀)
  have he : K.val * blockProjector b = blockProjector b * K.val := by
    apply (Units.mulLeft H).injective
    change H.val * (K.val * blockProjector b) = H.val * (blockProjector b * K.val)
    rw [← mul_assoc, hK, ← mul_assoc, mul_blockProjector_eq p H.val hH,
      mul_assoc, hK, mul_blockProjector_eq p H₀.val hH₀]
  ext i j
  have hm := congrArg (fun A : M => A ⟨a, i⟩ ⟨b, j⟩) he
  simpa [blockProjector, Matrix.mul_diagonal, Matrix.diagonal_mul, hab,
    sigmaMatrixBlock_apply] using hm

/-- For two nonsingular Hermitian forms with blocks paired by the same
involution, a block-diagonal change of basis reduces the first form to
signs on the fixed blocks and the second form on the paired blocks. -/
theorem exists_pairedBlock_sign_normalForm
    (p : α ≃ α) (hp : Function.Involutive p) (H H₀ : Mˣ)
    (hh : H.valᴴ = H.val) (hh₀ : H₀.valᴴ = H₀.val)
    (hH : ∀ a b, a ≠ p b → block H.val a b = 0)
    (hH₀ : ∀ a b, a ≠ p b → block H₀.val a b = 0) :
    ∃ (P : Mˣ) (signs : ∀ a, W a → Bool),
      (∀ a b, a ≠ b → block P.val a b = 0) ∧
      (∀ a, p a = a → block (P.valᴴ * H.val * P.val) a a =
        Matrix.diagonal (fun i => if signs a i then 1 else -1)) ∧
      ∀ a b, a ≠ b ∨ p a ≠ a → block (P.valᴴ * H.val * P.val) a b = block H₀.val a b := by
  classical
  let e := Fintype.equivFin α
  let K : Mˣ := H⁻¹ * H₀
  have hK : H.val * K.val = H₀.val := congrArg Units.val (mul_inv_cancel_left H H₀)
  have hKblock : ∀ a b, a ≠ b → block K.val a b = 0 :=
    inv_mul_block_of_same_support p H H₀ hH hH₀
  have hdiagK : K.val = blockDiagonal' (fun a => block K.val a a) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    by_cases hab : a = b
    · subst b
      rw [Matrix.blockDiagonal'_apply_eq, sigmaMatrixBlock_apply]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hab]
      exact congrArg (fun A : Matrix (W a) (W b) ℂ => A i j) (hKblock a b hab)
  have hunitK (a : α) : IsUnit (block K.val a a) :=
    sigmaMatrixBlock_isUnit_of_rowSupport K a (hKblock a)
  have hd (a : α) (ha : p a = a) :
      ∃ (P : (Matrix (W a) (W a) ℂ)ˣ) (s : W a → Bool),
        P.valᴴ * block H.val a a * P.val =
          Matrix.diagonal (fun i => if s i then 1 else -1) := by
    have hunit : IsUnit (block H.val a a) := by
      apply sigmaMatrixBlock_isUnit_of_rowSupport H a
      intro b hab
      apply hH
      intro h
      apply hab
      calc
        a = p a := ha.symm
        _ = p (p b) := congrArg p h
        _ = b := hp b
    have hherm : (block H.val a a)ᴴ = block H.val a a := by
      rw [← sigmaMatrixBlock_conjTranspose, hh]
    simpa only [IsUnit.unit_spec] using
      exists_conjTranspose_mul_eq_diagonal_signs hunit.unit (by
        simpa only [IsUnit.unit_spec] using hherm)
  have hchoices (a : α) :
      ∃ (P : (Matrix (W a) (W a) ℂ)ˣ) (s : W a → Bool),
        (p a = a → P.valᴴ * block H.val a a * P.val =
          Matrix.diagonal (fun i => if s i then 1 else -1)) ∧
        (e a < e (p a) → P.val = block K.val a a) ∧
        (e (p a) < e a → P.val = 1) := by
    by_cases ha : p a = a
    · obtain ⟨Q, s, hQ⟩ := hd a ha
      exact ⟨Q, s, fun _ => hQ, fun h => (lt_irrefl _ (ha ▸ h)).elim,
        fun h => (lt_irrefl _ (ha ▸ h)).elim⟩
    · rcases lt_or_gt_of_ne (show e a ≠ e (p a) from fun he =>
        ha (e.injective he).symm) with h | h
      · exact ⟨(hunitK a).unit, fun _ => false, fun he => (ha he).elim,
          fun _ => (hunitK a).unit_spec, fun h' => (not_lt_of_gt h h').elim⟩
      · exact ⟨1, fun _ => false, fun he => (ha he).elim,
          fun h' => (not_lt_of_gt h h').elim, fun _ => rfl⟩
  choose P₀ signs hfixed hless hgreater using hchoices
  let P : Mˣ := Units.map (Matrix.blockDiagonal'RingHom W ℂ).toMonoidHom
    (MulEquiv.piUnits.symm P₀)
  let S := P.valᴴ * H.val * P.val
  have hP (a b : α) :
      block S a b = (P₀ a).valᴴ * block H.val a b * (P₀ b).val := by
    change block ((Matrix.blockDiagonal' (fun a => (P₀ a).val))ᴴ * H.val *
      Matrix.blockDiagonal' (fun a => (P₀ a).val)) a b = _
    rw [sigmaMatrixBlock_mul_blockDiagonal, Matrix.blockDiagonal'_conjTranspose,
      sigmaMatrixBlock_blockDiagonal_mul]
  have hmatch (a b : α) (hab : p b = a) (hlt : e b < e a) :
      block S a b = block H₀.val a b := by
    have ha : p a = b := by rw [← hab, hp]
    rw [hP, hgreater a (by rwa [ha]), hless b (by rwa [hab]), Matrix.conjTranspose_one,
      Matrix.one_mul]
    conv_rhs => rw [← hK, hdiagK, sigmaMatrixBlock_mul_blockDiagonal]
  have hS : Sᴴ = S := by
    simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hh, mul_assoc]
  refine ⟨P, signs, fun a b hab => ?_, fun a ha => (hP a a).trans (hfixed a ha), ?_⟩
  · ext i j
    exact Matrix.blockDiagonal'_apply_ne (fun a => (P₀ a).val) i j hab
  · intro a b hh'
    by_cases hab : p b = a
    · have hne : a ≠ b := by
        intro he
        subst b
        exact hh'.elim (fun h => h rfl) (fun h => h hab)
      rcases lt_or_gt_of_ne (show e b ≠ e a from fun he => hne (e.injective he).symm) with h | h
      · exact hmatch a b hab h
      · have ha : p a = b := by rw [← hab, hp]
        calc
          block S a b = (block S b a)ᴴ := by rw [← sigmaMatrixBlock_conjTranspose, hS]
          _ = (block H₀.val b a)ᴴ := by rw [hmatch b a ha h]
          _ = block H₀.val a b := by rw [← sigmaMatrixBlock_conjTranspose, hh₀]
    · rw [hP, hH a b (Ne.symm hab), hH₀ a b (Ne.symm hab), Matrix.mul_zero, Matrix.zero_mul]

end Langlands.Sesquilinear
