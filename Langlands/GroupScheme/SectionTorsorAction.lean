import Langlands.GroupScheme.SectionExtensionEquivariance
import Langlands.GroupScheme.SectionOrbitFrames

/-! # Action of the section group on the torsor of a quotient object -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.ActionStabilizer

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C T : Over S}
  (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z)
  (f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b)
  (c : T ⟶ C)

/-- The image of a section group element in the ambient group, evaluated
at a point with the prescribed invariant. -/
def sectionOperator {V : Over T.left}
    (x : (Over.map T.hom).obj V ⟶ Z) (hx : x ≫ χ = basePoint V ≫ c)
    (h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X) :
    V ⟶ ((baseChange T.hom).obj G).X :=
  (baseChangePointsEquiv T.hom G V).symm <|
    sectionValue b χ ε f x (baseChangePointsEquiv c.left (fibreGroup b ε) V h).left
      (by
        refine (Over.w (baseChangePointsEquiv c.left (fibreGroup b ε) V h)).trans ?_
        exact congrArg (fun a => a.left) hx.symm)

/-- The section group acts on any quotient object with the prescribed
invariant, through the comparison homomorphism. -/
def SectionTorsorActionStatement : Prop :=
  ∀ {S : Scheme.{u}} {G : GroupScheme S} {Z C T : Over S}
    (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z)
    (f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b),
    IsEquivariantExtension b χ ε f → ∀ (c : T ⟶ C)
    (P : FppfTorsor ((baseChange T.hom).obj G)) (φ : (Over.map T.hom).obj P.X ⟶ Z),
    IsOrbitObject b χ (𝟙 Z) c P φ →
    ∃! d : SchemeAction ((baseChange c.left).obj (fibreGroup b ε)) P.X,
      (∀ {V : Over T.left} (h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X)
        (t : V ⟶ P.X) (hx : ((Over.map T.hom).map t ≫ φ) ≫ χ = basePoint V ≫ c),
        d.act h t = sectionOperator b χ ε f c ((Over.map T.hom).map t ≫ φ) hx h • t) ∧
      (∀ {V : Over T.left} (h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X)
        (g : V ⟶ ((baseChange T.hom).obj G).X) (t : V ⟶ P.X),
        d.act h (g • t) = g • d.act h t) ∧
      ∀ {V : Over T.left} (h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X)
        (t : V ⟶ P.X), (Over.map T.hom).map (d.act h t) ≫ φ = (Over.map T.hom).map t ≫ φ

end Langlands.GroupScheme.ActionStabilizer
