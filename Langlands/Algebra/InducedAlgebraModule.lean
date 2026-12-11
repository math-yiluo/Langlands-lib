import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Induction along a map of algebras -/

open scoped TensorProduct

namespace Langlands.Algebra.InducedAlgebraModule

noncomputable section

variable {C A B E : Type*} [CommRing C] [Ring A] [Ring B] [Algebra C A] [Algebra C B]
  [AddCommGroup E] [Module C E] (i : B →ₐ[C] A) (d : B →ₐ[C] Module.End C E)

/-- The `B`-balancing relations in the ordinary tensor product over `C`. -/
def relations : Submodule C (A ⊗[C] E) :=
  Submodule.span C {z | ∃ (a : A) (b : B) (e : E), z = (a * i b) ⊗ₜ[C] e - a ⊗ₜ[C] (d b e)}

/-- The induced space `A ⊗[B] E`, realized as a quotient over the commutative base. -/
abbrev Space := (A ⊗[C] E) ⧸ relations i d

/-- The class of a pure tensor in the induced space. -/
def tensor (a : A) (e : E) : Space i d := (relations i d).mkQ (a ⊗ₜ[C] e)

/-- The generator map `e ↦ 1 ⊗ e`. -/
def generator : E →ₗ[C] Space i d :=
  (relations i d).mkQ.comp (TensorProduct.mk C A E 1)

theorem generator_apply (e : E) : generator i d e = tensor i d 1 e := rfl

theorem balance (a : A) (b : B) (e : E) :
    tensor i d (a * i b) e = tensor i d a (d b e) := by
  apply sub_eq_zero.mp
  rw [tensor, tensor, ← map_sub]
  exact Submodule.Quotient.mk_eq_zero _ |>.mpr
    (Submodule.subset_span ⟨a, b, e, rfl⟩)

theorem hom_ext {V : Type*} [AddCommGroup V] [Module C V] {f g : Space i d →ₗ[C] V}
    (h : ∀ a e, f (tensor i d a e) = g (tensor i d a e)) : f = g := by
  apply (relations i d).quot_hom_ext
  exact DFunLike.congr_fun (TensorProduct.ext' (g := f.comp (relations i d).mkQ)
    (h := g.comp (relations i d).mkQ) h)

/-- The ordinary tensor product with left multiplication on the first factor. -/
def tensorLeft : A →ₐ[C] Module.End C (A ⊗[C] E) :=
  (Module.End.rTensorAlgHom C A E).comp (Algebra.lmul C A)

@[simp]
theorem tensorLeft_tmul (a x : A) (e : E) :
    (tensorLeft (C := C) a : Module.End C (A ⊗[C] E)) (x ⊗ₜ[C] e) = (a * x) ⊗ₜ[C] e :=
  rfl

private theorem relations_le_comap (a : A) :
    relations i d ≤ (relations i d).comap (tensorLeft (C := C) a) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, b, e, rfl⟩
  change tensorLeft (C := C) a _ ∈ relations i d
  rw [map_sub, tensorLeft_tmul, tensorLeft_tmul, ← mul_assoc]
  exact Submodule.subset_span ⟨a * x, b, e, rfl⟩

/-- The left action on the induced module, descending left multiplication on `A`. -/
def action : A →ₐ[C] Module.End C (Space i d) :=
  AlgHom.ofLinearMap
    ((relations i d).mapQLinear (relations i d) ∘ₗ
      (tensorLeft (C := C) (A := A) (E := E)).toLinearMap.codRestrict _
        (relations_le_comap i d))
    (by
      apply (relations i d).quot_hom_ext
      intro t
      change (relations i d).mkQ (tensorLeft (C := C) (1 : A) t) = (relations i d).mkQ t
      rw [map_one, Module.End.one_apply])
    (by
      intro a b
      apply (relations i d).quot_hom_ext
      intro t
      change (relations i d).mkQ (tensorLeft (C := C) (a * b) t) =
        (relations i d).mkQ (tensorLeft (C := C) a (tensorLeft (C := C) b t))
      rw [map_mul, Module.End.mul_apply])

@[simp]
theorem action_tensor (a x : A) (e : E) :
    action i d a (tensor i d x e) = tensor i d (a * x) e := by
  change (relations i d).mkQ (tensorLeft (C := C) a (x ⊗ₜ[C] e)) = _
  rw [tensorLeft_tmul, tensor]

theorem action_generator (a : A) (e : E) :
    action i d a (generator i d e) = tensor i d a e := by
  rw [generator_apply, action_tensor, mul_one]

end

end Langlands.Algebra.InducedAlgebraModule
