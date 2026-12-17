import Langlands.CategoryTheory.ShiftedEnd
import WeilConjectures.CategoryTheory.Monoidal.SubcategoryShiftNatTrans

/-! # Degree zero and the tensor unit in the ring of shifted endomorphisms -/

noncomputable section

open CategoryTheory MonoidalCategory

universe u v u' v'

namespace Langlands.CategoryTheory

namespace ShiftedEnd

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [∀ i : ℤ, (shiftFunctor C i).Additive] (X : C)

/-- Include ordinary endomorphisms as degree-zero classes. -/
def degreeZero : End X →+* ShiftedEnd X where
  toFun f := incl X 0 (ShiftedHom.mk₀ 0 rfl f.asHom)
  map_one' := rfl
  map_zero' := by
    change incl X 0 (ShiftedHom.mk₀ 0 rfl (0 : X ⟶ X)) = 0
    rw [ShiftedHom.mk₀_zero, map_zero]
  map_add' f g := by
    change incl X 0 (ShiftedHom.mk₀ 0 rfl (f.asHom + g.asHom)) = _
    rw [ShiftedHom.mk₀_add, map_add]
  map_mul' f g := by
    change incl X 0 (ShiftedHom.mk₀ 0 rfl (g.asHom ≫ f.asHom)) =
      incl X 0 (ShiftedHom.mk₀ 0 rfl f.asHom) * incl X 0 (ShiftedHom.mk₀ 0 rfl g.asHom)
    have h : ∀ x y : ShiftedHom X X 0, incl X 0 x * incl X 0 y =
        incl X 0 (y.comp x (zero_add 0)) := fun x y => DirectSum.of_mul_of _ _
    rw [h, ShiftedHom.mk₀_comp_mk₀]

end ShiftedEnd

open ShiftedEnd

/-- Degree-zero multiplication, functoriality and centrality at the tensor unit. -/
def ShiftedEndUnitStatement : Prop :=
  ∀ (C : Type u) [Category.{u'} C] [Preadditive C] [HasShift C ℤ]
    [∀ i : ℤ, (shiftFunctor C i).Additive],
    (∀ (X : C) (s : End X) (i : ℤ) (x : ShiftedHom X X i),
      incl X i x * degreeZero X s = incl X i (s.asHom ≫ x) ∧
      degreeZero X s * incl X i x = incl X i (x ≫ s.asHom⟦i⟧')) ∧
    (∀ (D : Type v) [Category.{v'} D] [Preadditive D] [HasShift D ℤ]
      [∀ i : ℤ, (shiftFunctor D i).Additive] (X : C) (Y : D)
      (F : C ⥤ D) [F.Additive] [F.CommShift ℤ] (e : F.obj X ≅ Y) (s : End X),
      ShiftedEnd.map F e (degreeZero X s) =
        degreeZero Y (.of (e.inv ≫ F.map s.asHom ≫ e.hom))) ∧
    ∀ [MonoidalCategory C] [((curriedTensor C).obj (𝟙_ C)).CommShift ℤ]
      [NatTrans.CommShift (leftUnitorNatTrans C) ℤ] (s : End (𝟙_ C))
      [NatTrans.CommShift ((curriedTensor C).map s.asHom) ℤ],
      (∀ (i : ℤ) (x : ShiftedHom (𝟙_ C) (𝟙_ C) i), s.asHom ≫ x = x ≫ s.asHom⟦i⟧') ∧
      ∀ x : ShiftedEnd (𝟙_ C), Commute (degreeZero (𝟙_ C) s) x

end Langlands.CategoryTheory
