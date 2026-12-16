import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Maps

/-! # Closed and locally closed subfunctors tested on affine schemes -/

universe u v

open CategoryTheory

namespace Langlands

variable {k : CommRingCat.{u}} {F F' : CommAlgCat.{u} k ⥤ Type v}

/-- A natural transformation `α : F' ⟶ F` of functors on commutative `k`-algebras is a closed
immersion on affine tests: each `α.app A` is injective, and for every `A` and every
`x : F.obj A` there is an ideal `I` of `A` such that, for every map of `k`-algebras
`f : A ⟶ B`, the image of `x` in `F.obj B` comes from `F'.obj B` exactly when `f` kills `I`.
In other words the pullback of `F'` along the point `x` of `F` is represented by the closed
subscheme `V(I)` of `Spec A`. -/
def IsClosedImmersionOnAffines (α : F' ⟶ F) : Prop :=
  (∀ A, Function.Injective (α.app A)) ∧
    ∀ (A : CommAlgCat.{u} k) (x : F.obj A), ∃ I : Ideal A,
      ∀ (B : CommAlgCat.{u} k) (f : A ⟶ B),
        F.map f x ∈ Set.range (α.app B) ↔ I ≤ RingHom.ker f.hom

/-- A natural transformation `α : F' ⟶ F` of functors on commutative `k`-algebras is an
immersion on affine tests: each `α.app A` is injective, and for every `A` and every
`x : F.obj A` there are an ideal `I` and a set `s` of elements of `A` such that, for every map
of `k`-algebras `f : A ⟶ B`, the image of `x` in `F.obj B` comes from `F'.obj B` exactly when
`f` kills `I` and the images of `s` generate the unit ideal of `B`. In other words the pullback
of `F'` along `x` is represented by the locally closed subscheme `V(I) ∩ ⋃_{a ∈ s} D(a)` of
`Spec A`. -/
def IsImmersionOnAffines (α : F' ⟶ F) : Prop :=
  (∀ A, Function.Injective (α.app A)) ∧
    ∀ (A : CommAlgCat.{u} k) (x : F.obj A), ∃ (I : Ideal A) (s : Set A),
      ∀ (B : CommAlgCat.{u} k) (f : A ⟶ B),
        F.map f x ∈ Set.range (α.app B) ↔
          I ≤ RingHom.ker f.hom ∧ Ideal.span (f.hom '' s) = ⊤

/-- A closed immersion on affine tests is an immersion on affine tests, with `s = {1}`. -/
theorem IsClosedImmersionOnAffines.isImmersionOnAffines {α : F' ⟶ F}
    (h : IsClosedImmersionOnAffines α) : IsImmersionOnAffines α := by
  refine ⟨h.1, fun A x => ?_⟩
  obtain ⟨I, hI⟩ := h.2 A x
  refine ⟨I, {1}, fun B f => ?_⟩
  rw [hI B f, Set.image_singleton, map_one, Ideal.span_singleton_one]
  simp

end Langlands
