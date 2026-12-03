import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Conductor elements under flat scalar extension -/

universe u v w

open scoped TensorProduct

noncomputable section

namespace Langlands.AlgebraicGeometry

variable {A : Type u} {B : Type v} {C : Type w} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C] [Module.Flat A C]

/-- The extension of an injective algebra map along a flat algebra is injective. -/
theorem injective_algebraMap_tensorProduct_of_flat
    (h : Function.Injective (algebraMap A B)) :
    Function.Injective (algebraMap C (C ⊗[A] B)) :=
  Algebra.TensorProduct.includeLeft_injective (S := C) h

/-- The extension of a conductor element along an algebra base change remains a conductor
element. The formula on pure tensors suffices to check divisibility. -/
theorem conductor_algebraMap_tensorProduct (a : A)
    (ha : ∀ b : B, ∃ d : A, algebraMap A B d = algebraMap A B a * b) :
    ∀ z : C ⊗[A] B, ∃ d : C,
      algebraMap C (C ⊗[A] B) d = algebraMap A (C ⊗[A] B) a * z := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul c b =>
    obtain ⟨d, hd⟩ := ha b
    refine ⟨c * algebraMap A C d, ?_⟩
    rw [Algebra.TensorProduct.algebraMap_apply']
    change (c * algebraMap A C d) ⊗ₜ[A] (1 : B) = (1 ⊗ₜ[A] algebraMap A B a) * (c ⊗ₜ[A] b)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← hd]
    rw [mul_comm c, ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  | add z z' hz hz' =>
    obtain ⟨d, hd⟩ := hz
    obtain ⟨d', hd'⟩ := hz'
    exact ⟨d + d', by rw [map_add, hd, hd', mul_add]⟩

end Langlands.AlgebraicGeometry
