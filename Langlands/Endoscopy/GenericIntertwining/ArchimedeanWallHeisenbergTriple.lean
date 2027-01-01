import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergCorner
import Langlands.Endoscopy.Classical.UnitaryParabolic

/-! # A signed three-coordinate unitary subgroup -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.Shimura.KottwitzDual Langlands.GroupScheme.SU3Root SU21
open scoped _root_.Matrix ComplexConjugate
open ComplexKernel (SU)

local instance : Algebra.IsQuadraticExtension ℝ ℂ := ⟨Complex.finrank_real_complex⟩
local notation "U₃" => SU21.group ℝ ℂ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ

/-- A coordinate, the middle coordinate and the opposite coordinate, in that order. -/
structure Triple (n : ℕ) where
  i : Fin n
  j : Fin n
  ne : i ≠ j
  fixed : j.rev = j

namespace Triple

variable {n : ℕ} (T : Triple n)

theorem ne_rev : T.i ≠ T.i.rev := by
  intro h
  have hj := T.fixed
  symm at h
  rw [Fin.ext_iff, Fin.val_rev] at hj h
  exact T.ne (Fin.ext (by omega))

theorem rev_ne : T.i.rev ≠ T.j := by rw [Fin.rev_ne_iff, T.fixed]; exact T.ne

def slot : Fin 3 → Fin n := ![T.i,T.j,T.i.rev]

theorem slot_injective : Function.Injective T.slot := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp [slot, T.ne, T.ne.symm, T.ne_rev, T.ne_rev.symm,
    T.rev_ne, T.rev_ne.symm]

private def s (a : Fin n) := (-1 : ℂ) ^ a.val

private theorem ss (a : Fin n) : s a * s a = 1 := by
  rw [s, ← pow_add, ← two_mul, pow_mul]; simp

private theorem star_s (a : Fin n) : star (s a) = s a := by simp [s]

include T in
private theorem s_rev (a : Fin n) : s a.rev = s a := by
  have hj := T.fixed
  rw [Fin.ext_iff, Fin.val_rev] at hj
  have h : s a.rev * s a = 1 := by
    rw [s, s, ← pow_add, show a.rev.val + a.val = 2 * T.j.val by rw [Fin.val_rev]; omega,
      pow_mul]; simp
  calc
    s a.rev = s a.rev * (s a * s a) := by rw [ss, mul_one]
    _ = s a := by rw [← mul_assoc, h, one_mul]

/-- The last column changes sign to match the middle entry of the Gram matrix. -/
def coeff : Fin 3 → ℂ := ![1,1,-s T.j * s T.i]

theorem star_coeff (a : Fin 3) : star (T.coeff a) = T.coeff a := by
  fin_cases a <;> simp [coeff, star_s, mul_comm]

theorem coeff_sq (a : Fin 3) : T.coeff a * T.coeff a = 1 := by
  fin_cases a <;> simp [coeff]
  rw [mul_mul_mul_comm, ss, ss, one_mul]

def columns : Matrix (Fin n) (Fin 3) ℂ :=
  fun k a => if k = T.slot a then T.coeff a else 0

theorem columns_gram : T.columnsᴴ * T.columns = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (T.slot a)]
  · simp only [Matrix.conjTranspose_apply, columns, ite_true, star_coeff,
      T.slot_injective.eq_iff]
    split <;> simp_all only [coeff_sq, mul_zero]
  · intro k _ hk
    simp [columns, hk]
  · simp

/-- Orthonormal embedding including the sign of the third column. -/
def corner : Corner 3 n := ⟨T.columns,T.columns_gram⟩

include T in
private theorem hermitian : (signedAntidiagonal n ℂ)ᴴ = signedAntidiagonal n ℂ := by
  ext a b
  rw [Matrix.conjTranspose_apply]
  change star (if a = b.rev then s b else 0) = if b = a.rev then s a else 0
  simp only [← Fin.rev_eq_iff (i := a), eq_comm (a := a.rev)]
  split
  · subst b
    rw [star_s, T.s_rev]
  · exact star_zero _

private theorem gram_star : (gram ℂ)ᴴ = gram ℂ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [gram]

private theorem signed_mul (k : Fin n) (a : Fin 3) :
    (signedAntidiagonal n ℂ * T.columns) k a = s k * T.columns k.rev a := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k.rev]
  · simp [signedAntidiagonal, s]
  · intro l _ hl; simp [signedAntidiagonal, hl]
  · simp

theorem form_columns : signedAntidiagonal n ℂ * T.corner.col =
    T.corner.col * ((-s T.j) • gram ℂ) := by
  change signedAntidiagonal n ℂ * T.columns = T.columns * _
  ext k a
  rw [T.signed_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  fin_cases a <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, gram, columns, slot, coeff, Fin.rev_eq_iff, T.fixed]
  · split
    · subst k; rw [T.s_rev, ← mul_assoc, ss, one_mul]
    · simp
  · split <;> simp_all
  · split
    · subst k; rw [mul_left_comm, ss, mul_one]
    · simp

private theorem star_eq (A : Mat 3) : conjugateTranspose (fieldInvolution ℝ ℂ) A = Aᴴ := by
  ext i j
  exact real_conjugation _

theorem preserves (g : U₃) : T.corner.hom g.val ∈ QuasiSplitUnitary.groupOf Complex.conjAe n := by
  rw [QuasiSplitUnitary.mem_groupOf_iff_conjTranspose Complex.conjAe (by ext z; exact star_star z)]
  change (T.corner.extend g.val.val)ᴴ * signedAntidiagonal n ℂ * T.corner.extend g.val.val = _
  apply T.corner.extend_form T.hermitian _ T.form_columns
  · have h := g.property.2
    rw [PreservesForm, star_eq] at h
    rw [Matrix.mul_smul, Matrix.smul_mul, h]
  · rw [Matrix.conjTranspose_smul, star_neg, star_s, gram_star]

/-- Extend the special unitary rank-one group by the identity in the other coordinates. -/
noncomputable def hom : U₃ →ₜ* QuasiSplitUnitary.groupOf Complex.conjAe n where
  toFun g := ⟨T.corner.hom g.val,T.preserves g⟩
  map_one' := Subtype.ext (map_one T.corner.hom)
  map_mul' g h := Subtype.ext (map_mul T.corner.hom g.val h.val)
  continuous_toFun := (T.corner.hom.continuous.comp continuous_subtype_val).subtype_mk _

theorem hom_val (g : U₃) : (T.hom g).val.val = T.corner.extend g.val.val := rfl

open private block_mul block_star block_one from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergMatrix

theorem compact_unitary (k : SU) :
    (T.hom (compactBlock k)).val.valᴴ * (T.hom (compactBlock k)).val.val = 1 := by
  rw [hom_val]
  apply T.corner.extend_unitary
  have hk : star k.val * k.val = 1 := k.property.1.1
  change (negativeBlock k.val)ᴴ * negativeBlock k.val = 1
  rw [← star_eq, block_star, ← block_mul, hk, block_one]

end Triple
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
