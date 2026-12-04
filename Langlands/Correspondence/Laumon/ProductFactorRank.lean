import Langlands.MathlibBase
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Dimension bounds on images of product factors -/

open CategoryTheory Limits

namespace CategoryTheory.Functor

/-- Let `P` be a product in a preadditive category and let `H` be an additive functor
to vector spaces. If `H P` is finite-dimensional and the image of one factor has its
full dimension, the image of every other factor is zero. -/
theorem isZero_obj_of_finrank_eq_of_isLimitFan
    {C : Type*} [Category C] [Preadditive C] {R : Type*} [Field R]
    (H : C ⥤ ModuleCat R) [H.Additive] {I : Type*} {A : I → C} {P : C}
    (p : ∀ i, P ⟶ A i) (hP : IsLimit (Fan.mk P p)) {i j : I} (hij : i ≠ j)
    (hFinite : Module.Finite R (H.obj P))
    (hDim : Module.finrank R (H.obj (A i)) = Module.finrank R (H.obj P)) :
    IsZero (H.obj (A j)) := by
  classical
  let q (a b : I) : A a ⟶ A b :=
    if h : a = b then eqToHom (congrArg A h) else 0
  let s (a : I) : A a ⟶ P := Fan.IsLimit.lift hP (q a)
  let inclusion (a : I) := (H.map (s a)).hom
  let projection (a : I) := (H.map (p a)).hom
  have hComp (a b : I) : H.map (s a) ≫ H.map (p b) = H.map (q a b) :=
    (H.map_comp (s a) (p b)).symm.trans
      (congrArg (fun f => H.map f) (Fan.IsLimit.fac hP (q a) b))
  have hSelf (a : I) (x : H.obj (A a)) : projection a (inclusion a x) = x := by
    have h : H.map (s a) ≫ H.map (p a) = 𝟙 _ := by
      simpa only [q, dite_eq_left rfl, eqToHom_refl, H.map_id] using hComp a a
    exact congrArg (fun f => ModuleCat.Hom.hom f x) h
  have hOther (a b : I) (hab : a ≠ b) (x : H.obj (A a)) :
      projection b (inclusion a x) = 0 := by
    have h : H.map (s a) ≫ H.map (p b) = 0 := by
      simpa only [q, dite_eq_right hab, H.map_zero] using hComp a b
    exact congrArg (fun f => ModuleCat.Hom.hom f x) h
  have hFactorFinite (a : I) : Module.Finite R (H.obj (A a)) :=
    Module.Finite.of_injective (inclusion a) (Function.LeftInverse.injective (hSelf a))
  have := hFactorFinite i
  have := hFactorFinite j
  let enter := LinearMap.coprod (inclusion i) (inclusion j)
  let exit := LinearMap.prod (projection i) (projection j)
  have hSplit : Function.LeftInverse exit enter := by
    rintro ⟨x, y⟩
    apply Prod.ext
    · change projection i (inclusion i x + inclusion j y) = x
      rw [LinearMap.map_add (projection i), hSelf, hOther j i hij.symm, add_zero]
    · change projection j (inclusion i x + inclusion j y) = y
      rw [LinearMap.map_add (projection j), hOther i j hij, hSelf, zero_add]
  have hBound := LinearMap.finrank_le_finrank_of_injective (f := enter) hSplit.injective
  rw [Module.finrank_prod, hDim] at hBound
  have hZero : Module.finrank R (H.obj (A j)) = 0 := by omega
  have := Module.finrank_zero_iff.mp hZero
  exact ModuleCat.isZero_of_subsingleton _

end CategoryTheory.Functor
