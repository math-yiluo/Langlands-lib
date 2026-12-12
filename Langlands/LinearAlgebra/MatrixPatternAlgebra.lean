import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Matrix algebras with prescribed zero entries -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace Langlands.MatrixPattern

universe u v w z

variable (R : Type u) (E : Type v) [CommRing R] [Ring E] [Algebra R E]
  {I : Type w} [Fintype I] [DecidableEq I] (p : I → I → Prop)
  (hp₁ : ∀ i, p i i) (hp₂ : ∀ ⦃i j k⦄, p i j → p j k → p i k)

/-- Matrices supported on the entries allowed by a reflexive and transitive relation. -/
def subalgebra : Subalgebra R (Matrix I I E) where
  carrier := {x | ∀ i j, ¬p i j → x i j = 0}
  mul_mem' {x y} hx hy i j hij := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : p i k
    · rw [hy k j (fun hkj => hij (hp₂ hik hkj)), mul_zero]
    · rw [hx i k hik, zero_mul]
  add_mem' {x y} hx hy i j hij := by
    rw [Matrix.add_apply, hx i j hij, hy i j hij, add_zero]
  zero_mem' _ _ _ := rfl
  one_mem' i j hij := by
    apply Matrix.one_apply_ne
    rintro rfl
    exact hij (hp₁ i)
  algebraMap_mem' r i j hij := by
    have hne : i ≠ j := by
      rintro rfl
      exact hij (hp₁ i)
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero]

@[simp] theorem mem_subalgebra (x : Matrix I I E) :
    x ∈ subalgebra R E p hp₁ hp₂ ↔ ∀ i j, ¬p i j → x i j = 0 := Iff.rfl

/-- The indices of the possibly nonzero matrix entries. -/
abbrev Entry := {ij : I × I // p ij.1 ij.2}

variable [DecidableRel p]

/-- Recording the allowed entries identifies the underlying module with a product. -/
def coordinateEquiv : subalgebra R E p hp₁ hp₂ ≃ₗ[R] (Entry p → E) where
  toFun x ij := x.val ij.val.1 ij.val.2
  invFun c :=
    ⟨Matrix.of fun i j => if h : p i j then c ⟨(i, j), h⟩ else 0,
      fun i j h => dite_eq_right h⟩
  left_inv x := by
    apply Subtype.ext
    ext i j
    change (if p i j then x.val i j else 0) = x.val i j
    by_cases h : p i j
    · exact ite_eq_left h
    · exact (ite_eq_right h).trans (x.property i j h).symm
  right_inv c := by
    funext ij
    exact dite_eq_left ij.property
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coordinateEquiv_apply (x : subalgebra R E p hp₁ hp₂) (ij : Entry p) :
    coordinateEquiv R E p hp₁ hp₂ x ij = x.val ij.val.1 ij.val.2 := rfl

/-- Retaining the permitted entries is a linear retraction of the inclusion in all matrices. -/
def entryProjection : Matrix I I E →ₗ[R] subalgebra R E p hp₁ hp₂ :=
  let coordinates : Matrix I I E →ₗ[R] (Entry p → E) :=
    { toFun := fun x ij => x ij.val.1 ij.val.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (coordinateEquiv R E p hp₁ hp₂).symm.toLinearMap.comp coordinates

theorem entryProjection_val (x : subalgebra R E p hp₁ hp₂) :
    entryProjection R E p hp₁ hp₂ x.val = x :=
  (coordinateEquiv R E p hp₁ hp₂).symm_apply_apply x

private def productCoordinates {κ : Type z} [Finite κ] (b : Module.Basis κ R E) :
    (Entry p → E) ≃ₗ[R] (Entry p × κ → R) where
  toFun x ik := b.equivFun (x ik.1) ik.2
  invFun c i := b.equivFun.symm fun k => c (i, k)
  left_inv x := by
    funext i
    exact b.equivFun.symm_apply_apply (x i)
  right_inv c := by
    funext ik
    exact congrFun (b.equivFun.apply_symm_apply fun k => c (ik.1, k)) ik.2
  map_add' x y := by
    funext ik
    exact congrFun (map_add b.equivFun (x ik.1) (y ik.1)) ik.2
  map_smul' r x := by
    funext ik
    exact congrFun (map_smul b.equivFun r (x ik.1)) ik.2

/-- A basis of the coefficient algebra gives a basis at each allowed entry. -/
def basis {κ : Type z} [Finite κ] (b : Module.Basis κ R E) :
    Module.Basis (Entry p × κ) R (subalgebra R E p hp₁ hp₂) :=
  Module.Basis.ofEquivFun
    ((coordinateEquiv R E p hp₁ hp₂).trans (productCoordinates R E p b))

variable (S : Type z) [CommRing S] [Algebra R S]

private def baseChangeLinearEquiv :
    S ⊗[R] subalgebra R E p hp₁ hp₂ ≃ₗ[S] subalgebra S (S ⊗[R] E) p hp₁ hp₂ :=
  ((coordinateEquiv R E p hp₁ hp₂).baseChange R S _ _).trans
    ((TensorProduct.piRight R S S (fun _ : Entry p => E)).trans
      (coordinateEquiv S (S ⊗[R] E) p hp₁ hp₂).symm)

private theorem baseChangeLinearEquiv_tmul_apply (s : S) (x : subalgebra R E p hp₁ hp₂)
    (i j : I) :
    (baseChangeLinearEquiv R E p hp₁ hp₂ S (s ⊗ₜ[R] x)).val i j = s ⊗ₜ[R] x.val i j := by
  by_cases h : p i j
  · let ij : Entry p := ⟨(i, j), h⟩
    change coordinateEquiv S (S ⊗[R] E) p hp₁ hp₂
      (baseChangeLinearEquiv R E p hp₁ hp₂ S (s ⊗ₜ[R] x)) ij = _
    simp only [baseChangeLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.baseChange_tmul, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
    rfl
  · rw [x.property i j h, TensorProduct.tmul_zero]
    exact (baseChangeLinearEquiv R E p hp₁ hp₂ S (s ⊗ₜ[R] x)).property i j h

/-- Extension of scalars acts entrywise on the supported matrix algebra. -/
def baseChangeEquiv :
    S ⊗[R] subalgebra R E p hp₁ hp₂ ≃ₐ[S] subalgebra S (S ⊗[R] E) p hp₁ hp₂ :=
  AlgEquiv.ofLinearEquiv (baseChangeLinearEquiv R E p hp₁ hp₂ S)
    (by
      apply Subtype.ext
      ext i j
      rw [Algebra.TensorProduct.one_def, baseChangeLinearEquiv_tmul_apply]
      change (1 : S) ⊗ₜ[R] ((1 : Matrix I I E) i j) = (1 : Matrix I I (S ⊗[R] E)) i j
      by_cases h : i = j
      · subst j
        simp [← Algebra.TensorProduct.one_def]
      · simp [Matrix.one_apply_ne h])
    (LinearMap.map_mul_of_map_mul_tmul (fun s t x y => by
      apply Subtype.ext
      ext i j
      simp only [LinearEquiv.coe_coe, baseChangeLinearEquiv_tmul_apply, Subalgebra.coe_mul,
        Matrix.mul_apply, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_sum]))

@[simp] theorem baseChangeEquiv_tmul_apply (s : S) (x : subalgebra R E p hp₁ hp₂)
    (i j : I) :
    (baseChangeEquiv R E p hp₁ hp₂ S (s ⊗ₜ[R] x)).val i j = s ⊗ₜ[R] x.val i j :=
  baseChangeLinearEquiv_tmul_apply R E p hp₁ hp₂ S s x i j

end Langlands.MatrixPattern
