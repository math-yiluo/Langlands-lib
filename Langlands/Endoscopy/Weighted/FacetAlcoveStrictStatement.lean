import Langlands.Endoscopy.Weighted.FacetHeckeFormula

/-! # Non-containment of adjacent alcove fixers -/

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u

/-- Across a unique separating wall the pointwise fixer of the second
alcove contains an element outside the pointwise fixer of the first. -/
def AlcoveFixerSeparationStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {t : Transport R k} {W : Words I} {N : ℕ} {c y : ToralPoint D ℚ},
    C.Realizes t → WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy W → ∀ (_ : C.Coordinates), t.Regular y → t.Regular c →
      (∃ H, {J | t.IsWall J ∧ Separates J c y} = {H}) →
      ¬ C.alcoveFixer t y ≤ C.alcoveFixer t c

end Langlands.Endoscopy.Weighted.Facet
