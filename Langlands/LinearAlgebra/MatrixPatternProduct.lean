import Langlands.LinearAlgebra.MatrixPatternAlgebra
import Mathlib.Algebra.Algebra.Subalgebra.Pi
import Mathlib.RingTheory.TensorProduct.Pi

/-! # Products of patterned matrix algebras -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace Langlands.MatrixPattern

variable (R : Type*) [CommRing R] {W I : Type*} [Fintype I] [DecidableEq I]
  (E : W → Type*) [∀ w, Ring (E w)] [∀ w, Algebra R (E w)]
  (p : W → I → I → Prop) (hdiag : ∀ w i, p w i i)
  (htrans : ∀ w ⦃i j k⦄, p w i j → p w j k → p w i k)

/-- Matrices in a product that satisfy the specified pattern in each factor. -/
def piSubalgebra : Subalgebra R (∀ w, Matrix I I (E w)) :=
  Subalgebra.pi Set.univ (fun w => subalgebra R (E w) (p w) (hdiag w) (htrans w))

theorem mem_piSubalgebra (x : ∀ w, Matrix I I (E w)) :
    x ∈ piSubalgebra R E p hdiag htrans ↔ ∀ w i j, ¬p w i j → x w i j = 0 := by
  simp [piSubalgebra]

/-- A product of entry cuts is the product of the individual supported algebras. -/
def piEquiv : piSubalgebra R E p hdiag htrans ≃ₐ[R]
    (∀ w, subalgebra R (E w) (p w) (hdiag w) (htrans w)) where
  toFun x w := ⟨x.val w, x.property w (Set.mem_univ w)⟩
  invFun x := ⟨fun w => (x w).val, fun w _ => (x w).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem piEquiv_apply_val (x : piSubalgebra R E p hdiag htrans) (w : W) :
    ((piEquiv R E p hdiag htrans x) w).val = x.val w := rfl

variable [∀ w, DecidableRel (p w)]

/-- Keep the allowed entries in each factor and set the excluded ones to zero. -/
def piEntryProjection :
    (∀ w, Matrix I I (E w)) →ₗ[R] piSubalgebra R E p hdiag htrans :=
  (piEquiv R E p hdiag htrans).symm.toLinearMap.comp
    (LinearMap.pi fun w =>
      (entryProjection R (E w) (p w) (hdiag w) (htrans w)).comp (LinearMap.proj w))

@[simp] theorem piEntryProjection_val (x : piSubalgebra R E p hdiag htrans) :
    piEntryProjection R E p hdiag htrans x.val = x := by
  apply (piEquiv R E p hdiag htrans).injective
  funext w
  change entryProjection R (E w) (p w) (hdiag w) (htrans w) (x.val w) =
    piEquiv R E p hdiag htrans x w
  exact entryProjection_val R (E w) (p w) (hdiag w) (htrans w)
    (piEquiv R E p hdiag htrans x w)

/-- A basis indexed by the factors, their permitted entries, and coefficient bases. -/
def piBasis [Finite W] {κ : W → Type*} [∀ w, Finite (κ w)]
    (b : ∀ w, Module.Basis (κ w) R (E w)) :
    Module.Basis (Σ w, Entry (p w) × κ w) R (piSubalgebra R E p hdiag htrans) :=
  Module.Basis.ofEquivFun
    ((piEquiv R E p hdiag htrans).toLinearEquiv.trans
      ((LinearEquiv.piCongrRight fun w =>
        (basis R (E w) (p w) (hdiag w) (htrans w) (b w)).equivFun).trans
          (LinearEquiv.piCurry R fun _ _ => R).symm))

variable (S : Type*) [CommRing S] [Algebra R S] [Fintype W] [DecidableEq W]

/-- Scalar extension acts entrywise on the supported matrix product. -/
def piBaseChangeEquiv : S ⊗[R] piSubalgebra R E p hdiag htrans ≃ₐ[S]
    piSubalgebra S (fun w => S ⊗[R] E w) p hdiag htrans :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S)
    (piEquiv R E p hdiag htrans)).trans <|
    (Algebra.TensorProduct.piRight R S S _).trans <|
      (AlgEquiv.piCongrRight fun w =>
        baseChangeEquiv R (E w) (p w) (hdiag w) (htrans w) S).trans
          (piEquiv S (fun w => S ⊗[R] E w) p hdiag htrans).symm

@[simp] theorem piBaseChangeEquiv_tmul_apply (s : S) (x : piSubalgebra R E p hdiag htrans)
    (w : W) (i j : I) :
    (piBaseChangeEquiv R E p hdiag htrans S (s ⊗ₜ[R] x)).val w i j = s ⊗ₜ[R] x.val w i j := by
  change (baseChangeEquiv R (E w) (p w) (hdiag w) (htrans w) S
    (s ⊗ₜ[R] (piEquiv R E p hdiag htrans x w))).val i j = _
  exact baseChangeEquiv_tmul_apply R (E w) (p w) (hdiag w) (htrans w) S s _ i j

end Langlands.MatrixPattern
