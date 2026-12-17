import Langlands.GroupScheme.SectionTorsorAction
import Langlands.GroupScheme.SectionOrbitGerbe

/-! # Twisting a quotient object over the parameter scheme -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.ActionStabilizer

open FppfTorsor FppfTorsor.TwistBaseChange
attribute [local instance] TwistBaseChange.action

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C T : Over S}
  [b : ModObj G.X Z] (χ : Z ⟶ C) (ε : C ⟶ Z)
  (f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b)
  (c : T ⟶ C)

/-- A balanced product of a section group torsor and the torsor of a
quotient object, with the descended equivariant map and its invariant. -/
structure SectionTorsorTwist (Q : FppfTorsor ((baseChange c.left).obj (fibreGroup b ε)))
    (A : QuotientObject.Fiber G Z T) where
  B : QuotientObject.Fiber G Z T
  parameter : OverParameter χ (𝟙 Z) c B
  q : Q.X ⊗ A.P.X ⟶ B.P.X
  isIso_pair : IsIso (lift (fst Q.X A.P.X) q)
  balanced : ∀ {V : Over T.left} (h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X)
      (r : V ⟶ Q.X) (t : V ⟶ A.P.X)
      (hx : point T.hom Z V (t ≫ A.a.hom) ≫ χ = basePoint V ≫ c),
    lift (h • r) t ≫ q =
      lift r (sectionOperator b χ ε f c (point T.hom Z V (t ≫ A.a.hom)) hx h • t) ≫ q
  equivariant : ∀ {V : Over T.left} (g : V ⟶ ((baseChange T.hom).obj G).X)
    (r : V ⟶ Q.X) (t : V ⟶ A.P.X), lift r (g • t) ≫ q = g • (lift r t ≫ q)
  descend : q ≫ B.a.hom = snd Q.X A.P.X ≫ A.a.hom

/-- Twisting at a prescribed parameter, including on singular orbits. -/
def SectionTorsorTwistStatement : Prop :=
  ∀ {S : Scheme.{u}} {G : GroupScheme S} [IsAffineHom G.X.hom] {Z C T : Over S}
    [b : ModObj G.X Z] (χ : Z ⟶ C) (ε : C ⟶ Z) [IsAffineHom (fibreGroup b ε).X.hom]
    [IsCommMonObj (fibreGroup b ε).X]
    (f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b),
    IsEquivariantExtension b χ ε f → ∀ (c : T ⟶ C)
    (Q : FppfTorsor ((baseChange c.left).obj (fibreGroup b ε)))
    (A : QuotientObject.Fiber G Z T), OverParameter χ (𝟙 Z) c A →
    Nonempty (SectionTorsorTwist χ ε f c Q A)

end Langlands.GroupScheme.ActionStabilizer
