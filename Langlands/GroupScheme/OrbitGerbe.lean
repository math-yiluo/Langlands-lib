import Langlands.GroupScheme.TorsorQuotient

/-! # The gerbe of objects locally in the orbit of a section -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor

variable {S : Scheme.{u}} {H G : GroupScheme S} {Z : Over S} [ModObj G.X Z]
  (k : H ⟶ G) (y : 𝟙_ (Over S) ⟶ Z)

/-- The subgroup represents the stabilizer of the chosen section. -/
def IsOrbitStabilizer : Prop :=
  Mono k.hom.hom ∧ ∀ {V : Over S} (g : V ⟶ G.X),
    g • (toUnit V ≫ y) = toUnit V ≫ y ↔ ∃ h : V ⟶ H.X, h ≫ k.hom.hom = g

/-- A frame of the quotient object over an fppf cover. -/
def HasLocalFrame (A : QuotientObject G Z) : Prop :=
  ∃ U : Over S, Flat U.hom ∧ LocallyOfFinitePresentation U.hom ∧ Surjective U.hom ∧
    ∃ x : U ⟶ A.P.X, x ≫ A.a.hom = toUnit U ≫ y

/-- A map of an `H`-torsor to the frames of a quotient object. -/
structure IsFrameMap (Q : FppfTorsor H) (A : QuotientObject G Z) (j : Q.X ⟶ A.P.X) : Prop where
  frame : j ≫ A.a.hom = toUnit Q.X ≫ y
  equivariant : ∀ {V : Over S} (h : V ⟶ H.X) (t : V ⟶ Q.X),
    (h • t) ≫ j = (h ≫ k.hom.hom) • (t ≫ j)

/-- A fully faithful functor identifying the groupoid of stabilizer torsors
with the quotient objects locally in the chosen orbit, by a natural family
of maps to the frames. -/
def IsOrbitInduction (F : FppfTorsor H ⥤ QuotientObject G Z) : Prop :=
  F.Full ∧ F.Faithful ∧ (∀ A, F.essImage A ↔ HasLocalFrame y A) ∧
    ∃ j : ∀ Q, Q.X ⟶ (F.obj Q).P.X,
      (∀ Q, IsFrameMap k y Q (F.obj Q) (j Q)) ∧
      ∀ {Q R : FppfTorsor H} (f : Q ⟶ R), f.iso.hom ≫ j R = j Q ≫ (F.map f).e.iso.hom

/-- Fibrewise neutrality for the orbit of a section with smooth affine
stabilizer in a smooth affine group. -/
def OrbitGerbeStatement : Prop :=
  ∀ {S : Scheme.{u}} {H G : GroupScheme S} [Smooth H.X.hom] [Smooth G.X.hom]
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom] {Z : Over S} [ModObj G.X Z]
    (k : H ⟶ G) (y : 𝟙_ (Over S) ⟶ Z), IsOrbitStabilizer k y →
    ∃ F : FppfTorsor H ⥤ QuotientObject G Z, IsOrbitInduction k y F

end Langlands.GroupScheme.FppfTorsor
