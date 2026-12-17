import Langlands.CategoryTheory.ShiftedEnd
import Mathlib.CategoryTheory.Adjunction.Additive

/-! # Homogeneous generators from a split adjoint image -/

noncomputable section

universe u v u' v' w

open CategoryTheory

namespace Langlands.CategoryTheory

namespace ShiftedEnd

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
  {A P : C} {B : D} (F : C ⥤ D) [F.CommShift ℤ] (e : F.obj A ≅ B)

/-- The class induced by an arrow from the image of an inverse shift of `A`. -/
def generator {d : ℤ} (a : A ≅ P⟦d⟧) (t : F.obj P ⟶ B) : ShiftedHom B B d :=
  e.inv ≫ ShiftedHom.map (a := d) a.hom F ≫ t⟦d⟧'

end ShiftedEnd

open ShiftedEnd

/-- If the right adjoint sends `B` to a sum of shifts of `A`, the corresponding
homogeneous generators give unique expansions with coefficients on the right. -/
def ShiftedGeneratorsStatement : Prop :=
  ∀ (C : Type u) [Category.{u'} C] [Preadditive C] [HasShift C ℤ]
    [∀ i : ℤ, (shiftFunctor C i).Additive] (A : C)
    (D : Type v) [Category.{v'} D] [Preadditive D] [HasShift D ℤ]
    [∀ i : ℤ, (shiftFunctor D i).Additive] (B : D)
    (F : C ⥤ D) [F.Additive] [F.CommShift ℤ] (G : D ⥤ C) (adj : F ⊣ G) (e : F.obj A ≅ B)
    (I : Type w) [Fintype I] (P : I → C) (d : I → ℤ) (a : ∀ j, A ≅ (P j)⟦d j⟧)
    (s : ∀ j, P j ⟶ G.obj B) (p : ∀ j, G.obj B ⟶ P j),
    (∑ j, p j ≫ s j) = 𝟙 (G.obj B) → (∀ j, s j ≫ p j = 𝟙 (P j)) →
    (∀ j k, j ≠ k → s j ≫ p k = 0) →
    Function.Bijective (fun y : I → ShiftedEnd A =>
      ∑ j, incl B (d j) (generator F e (a j) ((adj.homEquiv _ _).symm (s j))) *
        ShiftedEnd.map F e (y j))

end Langlands.CategoryTheory
