import Langlands.Representation.RealReductive.DiracInequalityStatement
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# A skew-Hermitian Clifford family of every size

For every `m`, the matrices `γ_a = Z ⊗ ⋯ ⊗ Z ⊗ (iX) ⊗ 1 ⊗ ⋯ ⊗ 1` (`iX` in slot `a`) on
`(ℂ²)^{⊗ m}`, with `X` the flip and `Z = diag(1, -1)`, are skew-Hermitian and satisfy
`γ_a γ_b + γ_b γ_a = -2 δ_ab` (Jordan–Wigner). Here `(ℂ²)^{⊗ m}` is the space of functions on
`Fin m → Bool`, and the family is transported to `Fin N`, `N = 2^m`, along an enumeration.
-/

noncomputable section

namespace Langlands.RealReductive.DiracGL

open Matrix

set_option autoImplicit false

variable {m : ℕ}

/-- Flip the bit in slot `a`. -/
def flipBit (a : Fin m) (s : Fin m → Bool) : Fin m → Bool := Function.update s a (!s a)

theorem flipBit_flipBit (a : Fin m) (s : Fin m → Bool) : flipBit a (flipBit a s) = s := by
  ext c
  by_cases h : c = a
  · subst h; simp [flipBit]
  · simp [flipBit, Function.update_of_ne h]

theorem flipBit_comm (a b : Fin m) (s : Fin m → Bool) :
    flipBit a (flipBit b s) = flipBit b (flipBit a s) := by
  ext c
  by_cases ha : c = a <;> by_cases hb : c = b
  · subst ha; subst hb; rfl
  · subst ha; simp [flipBit, Function.update_of_ne (Ne.symm hb), hb]
  · subst hb; simp [flipBit, Function.update_of_ne (Ne.symm ha), ha]
  · simp [flipBit, Function.update_of_ne ha, Function.update_of_ne hb]

theorem flipBit_apply_of_ne {a c : Fin m} (h : c ≠ a) (s : Fin m → Bool) :
    flipBit a s c = s c := by
  simp [flipBit, Function.update_of_ne h]

/-- The sign `∏_{c < a} (-1)^{s_c}`. -/
def bitSign (a : Fin m) (s : Fin m → Bool) : ℂ :=
  ∏ c ∈ Finset.univ.filter (· < a), (if s c then -1 else 1)

theorem bitSign_flipBit_self (a : Fin m) (s : Fin m → Bool) :
    bitSign a (flipBit a s) = bitSign a s := by
  unfold bitSign
  refine Finset.prod_congr rfl fun c hc => ?_
  have hca : c ≠ a := ne_of_lt (Finset.mem_filter.mp hc).2
  rw [flipBit_apply_of_ne hca]

theorem bitSign_flipBit_of_gt {a b : Fin m} (hab : b < a) (s : Fin m → Bool) :
    bitSign a (flipBit b s) = -bitSign a s := by
  unfold bitSign
  have hb : b ∈ Finset.univ.filter (· < a) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
  rw [← Finset.mul_prod_erase _ _ hb, ← Finset.mul_prod_erase _ _ hb]
  have hrest : ∏ c ∈ (Finset.univ.filter (· < a)).erase b,
      (if flipBit b s c then (-1 : ℂ) else 1) =
      ∏ c ∈ (Finset.univ.filter (· < a)).erase b, (if s c then (-1 : ℂ) else 1) := by
    refine Finset.prod_congr rfl fun c hc => ?_
    rw [flipBit_apply_of_ne (Finset.ne_of_mem_erase hc)]
  rw [hrest]
  simp only [flipBit, Function.update_self]
  cases s b <;> simp

theorem bitSign_flipBit_of_lt {a b : Fin m} (hab : a < b) (s : Fin m → Bool) :
    bitSign a (flipBit b s) = bitSign a s := by
  unfold bitSign
  refine Finset.prod_congr rfl fun c hc => ?_
  have hcb : c ≠ b := ne_of_lt (lt_trans (Finset.mem_filter.mp hc).2 hab)
  rw [flipBit_apply_of_ne hcb]

theorem bitSign_mul_self (a : Fin m) (s : Fin m → Bool) : bitSign a s * bitSign a s = 1 := by
  unfold bitSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun c _ => ?_
  cases s c <;> simp

theorem star_bitSign (a : Fin m) (s : Fin m → Bool) : star (bitSign a s) = bitSign a s := by
  unfold bitSign
  rw [star_prod]
  refine Finset.prod_congr rfl fun c _ => ?_
  cases s c <;> simp

/-- The Jordan–Wigner matrices on functions on `Fin m → Bool`. -/
def jwMatrix (a : Fin m) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  fun s t => if t = flipBit a s then Complex.I * bitSign a s else 0

theorem jwMatrix_mul_apply (a b : Fin m) (s u : Fin m → Bool) :
    (jwMatrix a * jwMatrix b) s u =
      Complex.I * bitSign a s * jwMatrix b (flipBit a s) u := by
  rw [Matrix.mul_apply]
  simp only [jwMatrix, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem jwMatrix_anticomm (a b : Fin m) :
    jwMatrix a * jwMatrix b + jwMatrix b * jwMatrix a =
      (if a = b then (-2 : ℂ) else 0) • (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) := by
  ext s u
  rw [Matrix.add_apply, jwMatrix_mul_apply, jwMatrix_mul_apply, Matrix.smul_apply,
    Matrix.one_apply]
  simp only [jwMatrix]
  rcases lt_trichotomy a b with hab | hab | hab
  · rw [ite_eq_right hab.ne, flipBit_comm b a, bitSign_flipBit_of_gt hab, bitSign_flipBit_of_lt hab]
    split_ifs <;> ring
  · subst hab
    rw [flipBit_flipBit, bitSign_flipBit_self, ite_eq_left rfl]
    have h := bitSign_mul_self a s
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    by_cases hus : u = s
    · subst hus
      simp only [ite_true]
      linear_combination (-2 : ℂ) * h + (2 * bitSign a u * bitSign a u) * hI
    · simp [hus, Ne.symm hus]
  · rw [ite_eq_right hab.ne', flipBit_comm b a, bitSign_flipBit_of_gt hab, bitSign_flipBit_of_lt hab]
    split_ifs <;> ring

theorem jwMatrix_conjTranspose (a : Fin m) : (jwMatrix a)ᴴ = -jwMatrix a := by
  ext s t
  simp only [conjTranspose_apply, Matrix.neg_apply, jwMatrix]
  by_cases h : t = flipBit a s
  · have h' : s = flipBit a t := by rw [h, flipBit_flipBit]
    rw [ite_eq_left h', ite_eq_left h, h, bitSign_flipBit_self, star_mul', star_bitSign, Complex.star_def,
      Complex.conj_I]
    ring
  · have h' : ¬ s = flipBit a t := fun h' => h (by rw [h', flipBit_flipBit])
    rw [ite_eq_right h', ite_eq_right h, star_zero, neg_zero]

/-- The size `2^m` of the Clifford module. -/
abbrev cliffordDim (m : ℕ) : ℕ := Fintype.card (Fin m → Bool)

/-- The Jordan–Wigner family transported to `Fin (2^m)`. -/
def cliffordFamily (a : Fin m) : Matrix (Fin (cliffordDim m)) (Fin (cliffordDim m)) ℂ :=
  reindex (Fintype.equivFin _) (Fintype.equivFin _) (jwMatrix a)

/-- **A skew-Hermitian Clifford family of every size.** -/
theorem isCliffordFamily_cliffordFamily : Dirac.IsCliffordFamily (cliffordFamily (m := m)) where
  anticomm a b := by
    simp only [cliffordFamily]
    rw [← coe_reindexAlgEquiv ℂ ℂ, ← map_mul, ← map_mul, ← map_add,
      jwMatrix_anticomm, map_smul, map_one]
  skew a := by
    simp only [cliffordFamily]
    rw [conjTranspose_reindex, jwMatrix_conjTranspose]
    rfl

end Langlands.RealReductive.DiracGL
