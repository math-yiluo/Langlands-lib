import Langlands.Algebra.MatrixAlgEquivInnerProof

/-! # Matrix algebra automorphisms over a product of fields -/

noncomputable section

set_option autoImplicit false

namespace Langlands.MatrixAlgebra

universe u v w

variable {J : Type u} {R : J → Type v} [∀ j, Field (R j)]
  {I : Type w} [Fintype I] [DecidableEq I]

private def evalMatrix (j : J) : Matrix I I (∀ k, R k) →+* Matrix I I (R j) :=
  (Pi.evalRingHom R j).mapMatrix

private def liftMatrix [DecidableEq J] (j : J) (M : Matrix I I (R j)) :
    Matrix I I (∀ k, R k) :=
  fun a b => Pi.single j (M a b)

@[simp] private theorem evalMatrix_liftMatrix [DecidableEq J] (j : J) (M : Matrix I I (R j)) :
    evalMatrix j (liftMatrix j M) = M := by
  ext a b
  exact Pi.single_eq_same j _

private theorem evalMatrix_congr (f : Matrix I I (∀ k, R k) ≃ₐ[∀ k, R k]
    Matrix I I (∀ k, R k)) (j : J) {M N : Matrix I I (∀ k, R k)}
    (h : evalMatrix j M = evalMatrix j N) : evalMatrix j (f M) = evalMatrix j (f N) := by
  classical
  let e : ∀ k, R k := Pi.single j 1
  have hcut : e • M = e • N := by
    ext a b k
    by_cases hk : k = j
    · subst k
      exact congrArg ((e j) * ·) (congrArg (fun X => X a b) h)
    · change e k * M a b k = e k * N a b k
      simp [e, Pi.single_eq_of_ne hk]
  have hs (X : Matrix I I (∀ k, R k)) : evalMatrix j (e • X) = evalMatrix j X := by
    ext a b
    change (e j) * X a b j = X a b j
    simp [e]
  rw [← hs (f M), ← hs (f N), ← map_smul f, ← map_smul f, hcut]

private def evalAlgHom [DecidableEq J]
    (f : Matrix I I (∀ k, R k) ≃ₐ[∀ k, R k] Matrix I I (∀ k, R k)) (j : J) :
    Matrix I I (R j) →ₐ[R j] Matrix I I (R j) where
  toFun M := evalMatrix j (f (liftMatrix j M))
  map_zero' := by
    rw [evalMatrix_congr f j (N := 0) (by rw [evalMatrix_liftMatrix, map_zero]),
      map_zero, map_zero]
  map_one' := by
    rw [evalMatrix_congr f j (N := 1) (by rw [evalMatrix_liftMatrix, map_one]),
      map_one, map_one]
  map_add' M N := by
    rw [evalMatrix_congr f j (N := liftMatrix j M + liftMatrix j N)
      (by rw [evalMatrix_liftMatrix, map_add, evalMatrix_liftMatrix, evalMatrix_liftMatrix]),
      map_add, map_add]
  map_mul' M N := by
    rw [evalMatrix_congr f j (N := liftMatrix j M * liftMatrix j N)
      (by rw [evalMatrix_liftMatrix, map_mul, evalMatrix_liftMatrix, evalMatrix_liftMatrix]),
      map_mul, map_mul]
  commutes' t := by
    let s : ∀ k, R k := Pi.single j t
    have hs : evalMatrix j (algebraMap (∀ k, R k) (Matrix I I (∀ k, R k)) s) =
        algebraMap (R j) (Matrix I I (R j)) t := by
      ext a b
      by_cases h : a = b <;> simp [evalMatrix, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_apply, h, s]
    rw [evalMatrix_congr f j (N := algebraMap _ _ s) (by rw [evalMatrix_liftMatrix, hs]),
      f.commutes, hs]

private theorem evalAlgHom_evalMatrix [DecidableEq J]
    (f : Matrix I I (∀ k, R k) ≃ₐ[∀ k, R k] Matrix I I (∀ k, R k)) (j : J)
    (M : Matrix I I (∀ k, R k)) :
    evalAlgHom f j (evalMatrix j M) = evalMatrix j (f M) :=
  evalMatrix_congr f j (evalMatrix_liftMatrix j _)

private def evalAlgEquiv [DecidableEq J]
    (f : Matrix I I (∀ k, R k) ≃ₐ[∀ k, R k] Matrix I I (∀ k, R k)) (j : J) :
    Matrix I I (R j) ≃ₐ[R j] Matrix I I (R j) :=
  AlgEquiv.ofAlgHom (evalAlgHom f j) (evalAlgHom f.symm j)
    (AlgHom.ext fun M => by
      change evalAlgHom f j (evalMatrix j (f.symm (liftMatrix j M))) = M
      rw [evalAlgHom_evalMatrix, f.apply_symm_apply, evalMatrix_liftMatrix])
    (AlgHom.ext fun M => by
      change evalAlgHom f.symm j (evalMatrix j (f (liftMatrix j M))) = M
      rw [evalAlgHom_evalMatrix, f.symm_apply_apply, evalMatrix_liftMatrix])

/-- Every algebra automorphism of a full matrix algebra over a product of
fields is inner. It preserves each factor and is inner over that field. -/
theorem exists_unit_conj_of_algEquiv_pi
    (f : Matrix I I (∀ j, R j) ≃ₐ[∀ j, R j] Matrix I I (∀ j, R j)) :
    ∃ U : (Matrix I I (∀ j, R j))ˣ, ∀ M,
      f M = U.val * M * (U⁻¹).val := by
  classical
  choose g hg using fun j : J => exists_unit_conj_of_algEquiv (evalAlgEquiv f j)
  let V : Matrix I I (∀ j, R j) := fun a b j => (g j).val a b
  let W : Matrix I I (∀ j, R j) := fun a b j => ((g j)⁻¹).val a b
  let U : (Matrix I I (∀ j, R j))ˣ :=
    { val := V
      inv := W
      val_inv := by
        ext a b j
        have h : evalMatrix j (V * W) = 1 := by rw [map_mul]; exact Units.val_inv (g j)
        exact (congrArg (fun M => M a b) h).trans (congrArg (fun M => M a b) (map_one (evalMatrix j))).symm
      inv_val := by
        ext a b j
        have h : evalMatrix j (W * V) = 1 := by rw [map_mul]; exact Units.inv_val (g j)
        exact (congrArg (fun M => M a b) h).trans (congrArg (fun M => M a b) (map_one (evalMatrix j))).symm }
  refine ⟨U, fun M => ?_⟩
  ext a b j
  have h : evalMatrix j (f M) = evalMatrix j (U.val * M * (U⁻¹).val) := by
    rw [← evalAlgHom_evalMatrix f j M, map_mul, map_mul]
    exact hg j (evalMatrix j M)
  exact congrArg (fun N => N a b) h

end Langlands.MatrixAlgebra
