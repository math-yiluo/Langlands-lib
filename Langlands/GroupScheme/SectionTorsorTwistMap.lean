import Langlands.GroupScheme.SectionTorsorTwist

/-! # Morphisms of balanced twists over a fixed parameter -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.ActionStabilizer

open FppfTorsor FppfTorsor.TwistBaseChange
attribute [local instance] TwistBaseChange.action

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C T : Over S}
  [b : ModObj G.X Z] {χ : Z ⟶ C} {ε : C ⟶ Z}
  {f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b}
  {c : T ⟶ C}
  {Q Q' : FppfTorsor ((baseChange c.left).obj (fibreGroup b ε))}
  {A A' : QuotientObject.Fiber G Z T}

/-- The arrow on twists is induced on the presentations by the two given arrows. -/
def SectionTorsorTwist.IsMap (D : SectionTorsorTwist χ ε f c Q A)
    (E : SectionTorsorTwist χ ε f c Q' A') (u : Q ⟶ Q') (v : A ⟶ A') (w : D.B ⟶ E.B) : Prop :=
  ∀ {V : Over T.left} (r : V ⟶ Q.X) (t : V ⟶ A.P.X),
    lift r t ≫ D.q ≫ w.e.iso.hom = lift (r ≫ u.iso.hom) (t ≫ v.e.iso.hom) ≫ E.q

/-- Any two balanced twist presentations admit a unique map over the given
arrows on the input groupoids. In particular, this compares choices of twists. -/
def SectionTorsorTwistMapStatement : Prop :=
  ∀ {S : Scheme.{u}} {G : GroupScheme S} {Z C T : Over S}
    [b : ModObj G.X Z] (χ : Z ⟶ C) (ε : C ⟶ Z) [IsCommMonObj (fibreGroup b ε).X]
    (f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b),
    IsEquivariantExtension b χ ε f → ∀ (c : T ⟶ C)
    {Q Q' : FppfTorsor ((baseChange c.left).obj (fibreGroup b ε))}
    {A A' : QuotientObject.Fiber G Z T},
    OverParameter χ (𝟙 Z) c A → OverParameter χ (𝟙 Z) c A' →
    ∀ (D : SectionTorsorTwist χ ε f c Q A) (E : SectionTorsorTwist χ ε f c Q' A')
      (u : Q ⟶ Q') (v : A ⟶ A'), ∃! w : D.B ⟶ E.B, D.IsMap E u v w

end Langlands.GroupScheme.ActionStabilizer
