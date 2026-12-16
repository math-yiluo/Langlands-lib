import Langlands.GroupScheme.FppfTorsor
import Langlands.GroupScheme.SectionOrbitStabilizer
import Langlands.GroupScheme.StabilizerTransport

/-! # Frames for a quotient by a group action with a section -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.ActionStabilizer

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C R T : Over S}
  (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z) (i : R ⟶ Z) (c : T ⟶ C)
  (P : FppfTorsor ((baseChange T.hom).obj G))
  (φ : (Over.map T.hom).obj P.X ⟶ R)

/-- The equivariant map of a torsor takes values in `R` over the parameter `c`. -/
def IsOrbitObject : Prop :=
  φ ≫ i ≫ χ = basePoint P.X ≫ c ∧
    ∀ {V : Over T.left} (g : V ⟶ ((baseChange T.hom).obj G).X) (x : V ⟶ P.X),
      (Over.map T.hom).map (g • x) ≫ φ ≫ i =
        b.act (baseChangePointsEquiv T.hom G V g) ((Over.map T.hom).map x ≫ φ ≫ i)

/-- A frame takes the equivariant map to the chosen section. -/
def IsSectionFrame {V : Over T.left} (x : V ⟶ P.X) : Prop :=
  (Over.map T.hom).map x ≫ φ ≫ i = basePoint V ≫ c ≫ ε

/-- Inclusion of the pullback of the section group in the acting group on the test. -/
def sectionGroupInclusion :
    (baseChange c.left).obj (fibreGroup b ε) ⟶ (baseChange T.hom).obj G :=
  (Descent.pullbackComparison ε.left c.left (c ≫ ε).left rfl (stabilizerGroup b)).hom ≫
    fibreInclusion b (c ≫ ε)

/-- A smooth surjective orbit map supplies fppf local frames, and the
pullback of the section stabilizer acts simply transitively on them. -/
def SectionOrbitFramesStatement : Prop :=
  ∀ {S : Scheme.{u}} {G : GroupScheme S} {Z C R : Over S} [IsSeparated Z.hom]
    (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z) (i : R ⟶ Z) (p : G.X ⊗ C ⟶ R)
    [Smooth p.left] [Surjective p.left],
    b.hom ≫ χ = snd G.X Z ≫ χ → ε ≫ χ = 𝟙 C → p ≫ i = sectionOrbit b ε →
    ∀ {T : Over S} (c : T ⟶ C) (P : FppfTorsor ((baseChange T.hom).obj G))
      (φ : (Over.map T.hom).obj P.X ⟶ R), IsOrbitObject b χ i c P φ →
      (∃ V : Over T.left, Flat V.hom ∧ LocallyOfFinitePresentation V.hom ∧ Surjective V.hom ∧
        ∃ x : V ⟶ P.X, IsSectionFrame ε i c P φ x) ∧
      (∀ {V : Over T.left} (x : V ⟶ P.X), IsSectionFrame ε i c P φ x →
        ∀ h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X,
          IsSectionFrame ε i c P φ ((h ≫ (sectionGroupInclusion b ε c).hom.hom) • x)) ∧
      ∀ {V : Over T.left} (x y : V ⟶ P.X), IsSectionFrame ε i c P φ x →
        IsSectionFrame ε i c P φ y →
        ∃! h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X,
          (h ≫ (sectionGroupInclusion b ε c).hom.hom) • x = y

end Langlands.GroupScheme.ActionStabilizer
