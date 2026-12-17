import Langlands.GroupScheme.SectionTorsorTwistMap
import Langlands.GroupScheme.TorsorProduct

/-! # Unit and associativity for twists of quotient objects -/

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
  {P Q : FppfTorsor ((baseChange c.left).obj (fibreGroup b ε))}
  {A : QuotientObject.Fiber G Z T}

/-- The section of a trivial twisting torsor inserts the unit factor. -/
def SectionTorsorTwist.IsUnit (D : SectionTorsorTwist χ ε f c P A)
    (s : 𝟙_ (Over T.left) ⟶ P.X) (w : A ⟶ D.B) : Prop :=
  ∀ {V : Over T.left} (t : V ⟶ A.P.X),
    t ≫ w.e.iso.hom = lift (toUnit V ≫ s) t ≫ D.q

/-- Reassociate the three representatives of a twist by a contracted product. -/
def IsTwistAssociator (K : ContractedProduct P Q) (W : SectionTorsorTwist χ ε f c K.Q A)
    (U : SectionTorsorTwist χ ε f c Q A) (D : SectionTorsorTwist χ ε f c P U.B)
    (w : W.B ⟶ D.B) : Prop :=
  ∀ {V : Over T.left} (p : V ⟶ P.X) (q : V ⟶ Q.X) (t : V ⟶ A.P.X),
    lift (lift p q ≫ K.q) t ≫ W.q ≫ w.e.iso.hom = lift p (lift q t ≫ U.q) ≫ D.q

/-- Existence and uniqueness of the unit and associativity constraints on
the groupoid of quotient objects over each parameter. -/
def SectionTwistConstraintsStatement : Prop :=
  ∀ {S : Scheme.{u}} {G : GroupScheme S} {Z C T : Over S}
    [b : ModObj G.X Z] (χ : Z ⟶ C) (ε : C ⟶ Z) [IsCommMonObj (fibreGroup b ε).X]
    (f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b),
    IsEquivariantExtension b χ ε f → ∀ (c : T ⟶ C)
    (A : QuotientObject.Fiber G Z T), OverParameter χ (𝟙 Z) c A →
    (∀ {P : FppfTorsor ((baseChange c.left).obj (fibreGroup b ε))}
      (D : SectionTorsorTwist χ ε f c P A) (s : 𝟙_ (Over T.left) ⟶ P.X),
      ∃! w : A ⟶ D.B, D.IsUnit s w) ∧
    ∀ {P Q : FppfTorsor ((baseChange c.left).obj (fibreGroup b ε))}
      (K : ContractedProduct P Q) (W : SectionTorsorTwist χ ε f c K.Q A)
      (U : SectionTorsorTwist χ ε f c Q A) (D : SectionTorsorTwist χ ε f c P U.B),
      ∃! w : W.B ⟶ D.B, IsTwistAssociator K W U D w

end Langlands.GroupScheme.ActionStabilizer
