import Langlands.GroupScheme.SectionTwistPullback

/-! # Twisting along arrows of the big site of the invariant base -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.ActionStabilizer

open FppfTorsor FppfTorsor.TwistBaseChange
attribute [local instance] TwistBaseChange.action

namespace SectionTorsorTwist

/-- Evaluate a torsor arrow over a map of test schemes. -/
abbrev along {S : Scheme.{u}} (H : GroupScheme S) {X Y : Over S} (i : X ⟶ Y)
    {P : Fiber H X} {Q : Fiber H Y} (a : P ⟶ (reindex H i).obj Q)
    {V : Over X.left} (r : V ⟶ P.X) : (Over.map i.left).obj V ⟶ Q.X :=
  point i.left Q.X V (r ≫ a.iso.hom)

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S} [b : ModObj G.X Z]
  {χ : Z ⟶ C} {ε : C ⟶ Z}
  {f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b}
  {X Y : Over C.left} {P : Fiber (fibreGroup b ε) X} {Q : Fiber (fibreGroup b ε) Y}
  {A : QuotientObject.Fiber G Z ((Over.map C.hom).obj X)}
  {B : QuotientObject.Fiber G Z ((Over.map C.hom).obj Y)}

/-- The map on twisted objects carries a balanced pair to the balanced pair
of its images over the original test scheme. -/
def IsArrow (D : SectionTorsorTwist χ ε f (basePoint X) P A)
    (E : SectionTorsorTwist χ ε f (basePoint Y) Q B) (i : X ⟶ Y)
    (a : P ⟶ (reindex (fibreGroup b ε) i).obj Q)
    (v : A ⟶ (QuotientObject.reindex G Z ((Over.map C.hom).map i)).obj B)
    (w : D.B ⟶ (QuotientObject.reindex G Z ((Over.map C.hom).map i)).obj E.B) : Prop :=
  ∀ {V : Over X.left} (r : V ⟶ P.X) (t : V ⟶ A.P.X),
    along G ((Over.map C.hom).map i) (Q := E.B.P) w.e (lift r t ≫ D.q) =
      lift (along (fibreGroup b ε) i (Q := Q) a r)
        (along G ((Over.map C.hom).map i) (Q := B.P) v.e t) ≫ E.q

end SectionTorsorTwist

set_option maxHeartbeats 1600000 in
/-- Unique functorial action on arrows over arbitrary parameter changes,
with the usual identity and composition comparisons of the two fibrations. -/
def SectionTwistArrowsStatement : Prop :=
  ∀ {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S}
    [b : ModObj G.X Z] (χ : Z ⟶ C) (ε : C ⟶ Z) [IsCommMonObj (fibreGroup b ε).X]
    (f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b),
    IsEquivariantExtension b χ ε f →
    let J := fibreGroup b ε
    let F := Over.map C.hom
    let R := fun {X Y : Over C.left} (i : X ⟶ Y) => QuotientObject.reindex G Z (F.map i)
    (∀ {X Y : Over C.left} (i : X ⟶ Y) {P : Fiber J X} {Q : Fiber J Y}
      {A : QuotientObject.Fiber G Z (F.obj X)} {B : QuotientObject.Fiber G Z (F.obj Y)},
      OverParameter χ (𝟙 Z) (basePoint X) A → OverParameter χ (𝟙 Z) (basePoint Y) B →
      ∀ (D : SectionTorsorTwist χ ε f (basePoint X) P A)
        (E : SectionTorsorTwist χ ε f (basePoint Y) Q B)
        (a : P ⟶ (reindex J i).obj Q) (v : A ⟶ (R i).obj B),
        ∃! w, D.IsArrow E i a v w) ∧
    (∀ {X : Over C.left} {P Q : Fiber J X} {A B : QuotientObject.Fiber G Z (F.obj X)}
      (D : SectionTorsorTwist χ ε f (basePoint X) P A)
      (E : SectionTorsorTwist χ ε f (basePoint X) Q B)
      (a : P ⟶ (reindex J (𝟙 X)).obj Q) (v : A ⟶ (R (𝟙 X)).obj B)
      (w : D.B ⟶ (R (𝟙 X)).obj E.B),
      D.IsArrow E (𝟙 X) a v w ↔ D.IsMap E (a ≫ (reindexId J X).hom.app Q)
        (v ≫ (QuotientObject.reindexId G Z (F.obj X)).hom.app B)
        (w ≫ (QuotientObject.reindexId G Z (F.obj X)).hom.app E.B)) ∧
    ∀ {X Y W : Over C.left} (i : X ⟶ Y) (j : Y ⟶ W)
      {P : Fiber J X} {Q : Fiber J Y} {L : Fiber J W}
      {A : QuotientObject.Fiber G Z (F.obj X)} {B : QuotientObject.Fiber G Z (F.obj Y)}
      {H : QuotientObject.Fiber G Z (F.obj W)}
      (D : SectionTorsorTwist χ ε f (basePoint X) P A)
      (E : SectionTorsorTwist χ ε f (basePoint Y) Q B)
      (M : SectionTorsorTwist χ ε f (basePoint W) L H)
      (a : P ⟶ (reindex J i).obj Q) (a' : Q ⟶ (reindex J j).obj L)
      (v : A ⟶ (R i).obj B) (v' : B ⟶ (R j).obj H)
      (w : D.B ⟶ (R i).obj E.B) (w' : E.B ⟶ (R j).obj M.B),
      D.IsArrow E i a v w → E.IsArrow M j a' v' w' →
      D.IsArrow M (i ≫ j)
        (a ≫ (reindex J i).map a' ≫ (reindexComp J i j).hom.app L)
        (v ≫ (R i).map v' ≫ (QuotientObject.reindexComp G Z (F.map i) (F.map j)).hom.app H)
        (w ≫ (R i).map w' ≫ (QuotientObject.reindexComp G Z (F.map i) (F.map j)).hom.app M.B)

end Langlands.GroupScheme.ActionStabilizer
