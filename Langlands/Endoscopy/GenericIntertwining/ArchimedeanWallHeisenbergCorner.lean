import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergMatrix

/-! # Extending matrices on orthonormal columns -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open scoped _root_.Matrix _root_.Matrix.Norms.Operator

local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ

/-- Orthonormal columns carrying a smaller matrix group in the ambient group. -/
structure Corner (m n : ℕ) where
  col : Matrix (Fin n) (Fin m) ℂ
  gram : colᴴ * col = 1

namespace Corner

variable {m n : ℕ} (E : Corner m n)

/-- Act by zero on the orthogonal complement. -/
def push : Mat m →ₗ[ℂ] Mat n where
  toFun A := E.col * A * E.colᴴ
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' a A := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem push_apply (A : Mat m) : E.push A = E.col * A * E.colᴴ := rfl

theorem push_mul (A B : Mat m) : E.push (A * B) = E.push A * E.push B := by
  rw [push_apply, push_apply, push_apply, Matrix.mul_assoc (E.col * A) E.colᴴ,
    ← Matrix.mul_assoc E.colᴴ, ← Matrix.mul_assoc E.colᴴ, E.gram, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem push_star (A : Mat m) : E.push Aᴴ = (E.push A)ᴴ := by
  simp only [push_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem push_pow (A : Mat m) (k : ℕ) : E.push (A ^ (k + 1)) = E.push A ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ _ (k+1), push_mul, ih, pow_succ _ (k+1)]

/-- Act by the identity on the orthogonal complement. -/
def extend (A : Mat m) : Mat n := 1 + E.push (A - 1)

theorem extend_one : E.extend 1 = 1 := by simp [extend]

theorem extend_mul (A B : Mat m) : E.extend (A * B) = E.extend A * E.extend B := by
  have h : A * B - 1 = (A - 1) + (B - 1) + (A - 1) * (B - 1) := by noncomm_ring
  rw [extend, extend, extend, h, map_add, map_add, push_mul]
  noncomm_ring

theorem extend_star (A : Mat m) : E.extend Aᴴ = (E.extend A)ᴴ := by
  rw [extend, extend, Matrix.conjTranspose_add, Matrix.conjTranspose_one, ← push_star,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one]

theorem continuous_extend : Continuous E.extend := by
  unfold extend
  exact continuous_const.add (E.push.continuous_of_finiteDimensional.comp
    (continuous_id.sub continuous_const))

theorem extend_col (A : Mat m) : E.extend A * E.col = E.col * A := by
  rw [extend, Matrix.add_mul, Matrix.one_mul, push_apply, Matrix.mul_assoc _ E.colᴴ,
    E.gram, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]

theorem extend_unitary {A : Mat m} (h : Aᴴ * A = 1) : (E.extend A)ᴴ * E.extend A = 1 := by
  rw [← extend_star, ← extend_mul, h, extend_one]

/-- Extend isometries of an invariant nondegenerate block of a Hermitian form. -/
theorem extend_form {J : Mat n} {B A : Mat m} (hJ : Jᴴ = J) (hB : Bᴴ = B)
    (h : J * E.col = E.col * B) (hA : Aᴴ * B * A = B) :
    (E.extend A)ᴴ * J * E.extend A = J := by
  have ht := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hJ, hB] at ht
  have hl (X : Mat m) : J * E.push X = E.push (B * X) := by
    rw [push_apply, push_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc E.col]
  have hr (X : Mat m) : E.push X * J = E.push (X * B) := by
    rw [push_apply, push_apply, Matrix.mul_assoc _ E.colᴴ, ht]
    simp only [Matrix.mul_assoc]
  have he : (Aᴴ - 1) * B + B * (A - 1) + (Aᴴ - 1) * B * (A - 1) = 0 := by
    calc
      _ = Aᴴ * B * A - B := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr hA
  rw [← extend_star, extend, extend, Matrix.add_mul, Matrix.one_mul, hr, Matrix.mul_add,
    Matrix.mul_one, Matrix.add_mul, hl, ← push_mul, ← map_add, add_assoc, ← map_add,
    add_assoc ((Aᴴ - 1) * B) _ _ |>.symm, he, map_zero, add_zero]

/-- The group extension agrees with the exponential of the Lie algebra inclusion. -/
theorem extend_exp (X : Mat m) : E.extend (NormedSpace.exp X) = NormedSpace.exp (E.push X) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X
  have h' := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (E.push X)
  rw [← hasSum_nat_add_iff' 1] at h h'
  simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
    inv_one, pow_zero, one_smul] at h h'
  have ht := h.map E.push.toAddMonoidHom E.push.continuous_of_finiteDimensional
  simp only [Function.comp_def, LinearMap.toAddMonoidHom_coe, map_smul, push_pow] at ht
  rw [extend, add_comm]
  exact eq_sub_iff_add_eq.mp (ht.unique h')

/-- The continuous general linear group homomorphism defined by extension. -/
def hom : GL (Fin m) ℂ →ₜ* GL (Fin n) ℂ where
  toFun g := ⟨E.extend g.val, E.extend g.inv,
    by rw [← E.extend_mul, g.val_inv, E.extend_one],
    by rw [← E.extend_mul, g.inv_val, E.extend_one]⟩
  map_one' := Units.ext E.extend_one
  map_mul' g k := Units.ext (E.extend_mul g.val k.val)
  continuous_toFun := Units.continuous_iff.mpr
    ⟨E.continuous_extend.comp Units.continuous_val,
      E.continuous_extend.comp (Units.continuous_val.comp continuous_inv)⟩

theorem hom_val (g : GL (Fin m) ℂ) : (E.hom g).val = E.extend g.val := rfl

end Corner
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
