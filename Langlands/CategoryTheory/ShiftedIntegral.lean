import Langlands.CategoryTheory.ShiftedEndUnit
import Mathlib.CategoryTheory.Adjunction.Additive

/-! # Integration on shifted endomorphisms by adjunction -/

noncomputable section

open CategoryTheory

universe u v u' v'

namespace Langlands.CategoryTheory

open ShiftedEnd

/-- Integration of a shifted class written using an arbitrary intermediate
object `P`. The identification `t` accounts for the degree of the trace. -/
def IsShiftedIntegral {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
    [∀ i : ℤ, (shiftFunctor C i).Additive] [∀ i : ℤ, (shiftFunctor D i).Additive]
    {A : C} {B T : D} {F : C ⥤ D} [F.CommShift ℤ] {R : D ⥤ C}
    (adj : F ⊣ R) (e : F.obj A ≅ B) {n : ℤ} (t : T ≅ B⟦n⟧) (τ : R.obj T ⟶ A)
    (I : ShiftedEnd B →+ ShiftedEnd A) : Prop :=
  ∀ (P : C) (m k : ℤ) (h : n + m = k) (u : ShiftedHom A P m) (v : F.obj P ⟶ T),
    I (incl B k (ShiftedHom.comp (e.inv ≫ u.map F ≫ v⟦m⟧') t.hom h)) =
      incl A m (u ≫ ((adj.homEquiv P T) v ≫ τ)⟦m⟧')

/-- Integration exists uniquely, has degree `-n`, evaluates on degree `n`
by the ordinary adjunction, and commutes with products on the right by
pulled back classes. -/
def ShiftedIntegralStatement : Prop :=
  ∀ (C : Type u) [Category.{u'} C] [Preadditive C] [HasShift C ℤ]
    [∀ i : ℤ, (shiftFunctor C i).Additive] (A : C)
    (D : Type v) [Category.{v'} D] [Preadditive D] [HasShift D ℤ]
    [∀ i : ℤ, (shiftFunctor D i).Additive] (B T : D)
    (F : C ⥤ D) [F.Additive] [F.CommShift ℤ] (R : D ⥤ C) (adj : F ⊣ R)
    (e : F.obj A ≅ B) (n : ℤ) (t : T ≅ B⟦n⟧) (τ : R.obj T ⟶ A),
    (∃! I, IsShiftedIntegral adj e t τ I) ∧
    ∀ I, IsShiftedIntegral adj e t τ I →
      (∀ (k : ℤ) (x : ShiftedHom B B k), ∃ y : ShiftedHom A A (k - n),
        I (incl B k x) = incl A (k - n) y) ∧
      (∀ x : ShiftedHom B B n, I (incl B n x) =
        degreeZero A (.of ((adj.homEquiv A T) (e.hom ≫ x ≫ t.inv) ≫ τ))) ∧
      ∀ x y, I (x * ShiftedEnd.map F e y) = I x * y

end Langlands.CategoryTheory
