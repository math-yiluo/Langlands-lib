import Langlands.GroupScheme.OrbitGerbe
import Langlands.GroupScheme.SectionOrbitFrames
import Langlands.GroupScheme.TorsorQuotientRestriction

/-! # The quotient over an invariant parameter -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.ActionStabilizer

open FppfTorsor FppfTorsor.TwistBaseChange
attribute [local instance] TwistBaseChange.action

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C R T : Over S} [ModObj G.X R]

/-- The point of the open subscheme over the test scheme chosen by the section. -/
def orbitPoint (s : C ⟶ R) (c : T ⟶ C) :
    𝟙_ (Over T.left) ⟶ (Over.pullback T.hom).obj R :=
  (point T.hom R _).symm (basePoint _ ≫ c ≫ s)

/-- The invariant of the equivariant map equals the given parameter. -/
def OverParameter (χ : Z ⟶ C) (i : R ⟶ Z) (c : T ⟶ C)
    (A : QuotientObject.Fiber G R T) : Prop :=
  point T.hom R A.P.X A.a.hom ≫ i ≫ χ = basePoint A.P.X ≫ c

/-- Fibrewise neutralization by the group over the section. -/
def NeutralOverParameter (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z) (i : R ⟶ Z)
    (s : C ⟶ R) (c : T ⟶ C) : Prop :=
  ∃ F : FppfTorsor ((baseChange c.left).obj (fibreGroup b ε)) ⥤ QuotientObject.Fiber G R T,
    IsOrbitInduction (sectionGroupInclusion b ε c) (orbitPoint s c) F ∧
    ∀ A, F.essImage A ↔ OverParameter χ i c A

/-- A smooth orbit covering the open identifies the quotient over each
parameter with the groupoid of torsors for the pulled-back section group. -/
def SectionOrbitGerbeStatement : Prop :=
  ∀ {S : Scheme.{u}} {G : GroupScheme S} [Smooth G.X.hom] [IsAffineHom G.X.hom]
    {Z C R : Over S} [IsSeparated Z.hom] [ModObj G.X R]
    (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z) (i : R ⟶ Z) [Mono i]
    [IsOpenImmersion i.left] (s : C ⟶ R) (p : G.X ⊗ C ⟶ R)
    [Smooth p.left] [Surjective p.left],
    (∀ {V : Over S} (g : V ⟶ G.X) (r : V ⟶ R), (g • r) ≫ i = b.act g (r ≫ i)) →
    b.hom ≫ χ = snd G.X Z ≫ χ → ε ≫ χ = 𝟙 C → s ≫ i = ε → p ≫ i = sectionOrbit b ε →
    ∀ {T : Over S} (c : T ⟶ C), NeutralOverParameter b χ ε i s c

end Langlands.GroupScheme.ActionStabilizer
