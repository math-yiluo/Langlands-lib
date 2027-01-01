import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Opposites

/-! # Composing exchanges of first and second adjointness -/

open CategoryTheory

namespace Langlands.CategoryTheory.DualityExchange

universe vC vM uC uM

/-- Comparison along `i'`, then `j`, then `i` for the composite of two
contravariant functors. The first comparison passes through an opposite. -/
def composite {C : Type uC} {M : Type uM} [Category.{vC} C] [Category.{vM} M]
    {i j i' : M ⥤ C} {D E : Cᵒᵖ ⥤ C} {d e : Mᵒᵖ ⥤ M}
    (θ : d ⋙ j ≅ i'.op ⋙ D) (φ : e ⋙ i ≅ j.op ⋙ E) :
    (d.rightOp ⋙ e) ⋙ i ≅ i' ⋙ D.rightOp ⋙ E :=
  Functor.isoWhiskerLeft d.rightOp φ ≪≫
    Functor.isoWhiskerRight ((Functor.leftOpRightOpEquiv M C).functor.mapIso θ.symm.op) E

/-- Passage through the opposite and pasting of the two mate equations.
The middle adjunction has restriction on the left. -/
def CompositeMatesStatement : Prop :=
  ∀ {C : Type uC} {M : Type uM} [Category.{vC} C] [Category.{vM} M]
    {i j i' : M ⥤ C} {r s r' : C ⥤ M}
    (a : i ⊣ r) (b : s ⊣ j) (a' : i' ⊣ r')
    {D E : Cᵒᵖ ⥤ C} {d e : Mᵒᵖ ⥤ M}
    (θ : d ⋙ j ≅ i'.op ⋙ D) (χ : D ⋙ s ≅ r'.op ⋙ d)
    (φ : e ⋙ i ≅ j.op ⋙ E) (ψ : E ⋙ r ≅ s.op ⋙ e),
    mateEquiv a'.op b χ.hom = θ.inv → mateEquiv b.op a φ.hom = ψ.inv →
    mateEquiv a' b.op (G := d.rightOp) (H := D.rightOp) θ.inv.rightOp = χ.hom.rightOp ∧
    mateEquiv a' a (composite θ φ).hom = (composite χ ψ).inv

end Langlands.CategoryTheory.DualityExchange
