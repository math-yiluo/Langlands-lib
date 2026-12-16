import Langlands.GroupScheme.FppfTorsor

/-! # The torsor cut out by a frame equation -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor

variable {S : Scheme.{u}} {H G : GroupScheme S} {Z : Over S}

/-- The solution scheme of `a = d`, as an `H`-torsor inside a `G`-torsor. -/
structure FrameBundle (k : H ⟶ G) (P : FppfTorsor G) (a d : P.X ⟶ Z) where
  Q : FppfTorsor H
  j : Q.X ⟶ P.X
  mono : Mono j
  frame : j ≫ a = j ≫ d
  lift : ∀ {V : Over S} (x : V ⟶ P.X), x ≫ a = x ≫ d → ∃ t : V ⟶ Q.X, t ≫ j = x
  equivariant : ∀ {V : Over S} (h : V ⟶ H.X) (t : V ⟶ Q.X),
    (h • t) ≫ j = (h ≫ k.hom.hom) • (t ≫ j)

attribute [instance] FrameBundle.mono

/-- A frame equation with fppf local solutions and simply transitive
action of a smooth group gives a scheme torsor. -/
def OrbitFrameTorsorStatement : Prop :=
  ∀ {S : Scheme.{u}} {H G : GroupScheme S} [Smooth H.X.hom] {Z : Over S}
    (k : H ⟶ G) (P : FppfTorsor G) (a d : P.X ⟶ Z),
    (∃ U : Over S, Flat U.hom ∧ LocallyOfFinitePresentation U.hom ∧ Surjective U.hom ∧
      ∃ x : U ⟶ P.X, x ≫ a = x ≫ d) →
    (∀ {V : Over S} (x : V ⟶ P.X), x ≫ a = x ≫ d → ∀ h : V ⟶ H.X,
      ((h ≫ k.hom.hom) • x) ≫ a = ((h ≫ k.hom.hom) • x) ≫ d) →
    (∀ {V : Over S} (x y : V ⟶ P.X), x ≫ a = x ≫ d → y ≫ a = y ≫ d →
      ∃! h : V ⟶ H.X, (h ≫ k.hom.hom) • x = y) →
    ∃ B : FrameBundle k P a d, Smooth B.Q.X.hom

end Langlands.GroupScheme.FppfTorsor
