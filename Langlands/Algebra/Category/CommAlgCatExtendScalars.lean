import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Extension of scalars for commutative algebras -/

universe u

open CategoryTheory TensorProduct

namespace Langlands.CommAlgCat

variable (R : CommRingCat.{u}) (K : Type u) [CommRing K] [Algebra R K]

/-- Extension of scalars `A ↦ K ⊗[R] A` from commutative `R`-algebras to commutative
`K`-algebras, acting on maps by `id ⊗ f`. -/
noncomputable def extendScalars : _root_.CommAlgCat.{u} R ⥤ _root_.CommAlgCat.{u} (CommRingCat.of K) where
  obj A := _root_.CommAlgCat.of (CommRingCat.of K) (K ⊗[R] A)
  map f := _root_.CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id K K) f.hom)
  map_id A := by
    apply _root_.CommAlgCat.hom_ext
    exact Algebra.TensorProduct.map_id
  map_comp f g := by
    apply _root_.CommAlgCat.hom_ext
    apply Algebra.TensorProduct.ext'
    intro x a
    rfl

@[simp] theorem extendScalars_obj (A : _root_.CommAlgCat.{u} R) :
    ((extendScalars R K).obj A : Type u) = (K ⊗[R] A) := rfl

@[simp] theorem extendScalars_map_tmul {A B : _root_.CommAlgCat.{u} R} (f : A ⟶ B) (x : K) (a : A) :
    ((extendScalars R K).map f).hom (x ⊗ₜ[R] a) = x ⊗ₜ[R] f.hom a := rfl

end Langlands.CommAlgCat
