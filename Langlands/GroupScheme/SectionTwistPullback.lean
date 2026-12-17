import Langlands.GroupScheme.SectionTorsorTwistMap

/-! # Pullback comparison for twists of quotient objects -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.ActionStabilizer

open FppfTorsor FppfTorsor.TwistBaseChange
attribute [local instance] TwistBaseChange.action

/-- Restriction preserves the prescribed parameter, and the twist of
the restrictions compares uniquely with the restriction of the twist. -/
def SectionTwistPullbackStatement : Prop :=
  ∀ {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S}
    [b : ModObj G.X Z] (χ : Z ⟶ C) (ε : C ⟶ Z) [IsCommMonObj (fibreGroup b ε).X]
    (f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b),
    IsEquivariantExtension b χ ε f → ∀ {X Y : Over C.left} (g : X ⟶ Y)
      (A : QuotientObject.Fiber G Z ((Over.map C.hom).obj Y)),
      OverParameter χ (𝟙 Z) (basePoint Y) A →
      let R := QuotientObject.reindex G Z ((Over.map C.hom).map g)
      OverParameter χ (𝟙 Z) (basePoint X) (R.obj A) ∧
      ∀ {Q : Fiber (fibreGroup b ε) Y}
        (D : SectionTorsorTwist χ ε f (basePoint Y) Q A)
        (E : SectionTorsorTwist χ ε f (basePoint X)
          ((reindex (fibreGroup b ε) g).obj Q) (R.obj A)),
        ∃! w : E.B ⟶ R.obj D.B, E.q ≫ w.e.iso.hom = binary g.left D.q

end Langlands.GroupScheme.ActionStabilizer
