import Langlands.GroupScheme.SchemeActionStabilizer
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Pulling a stabilizer back along a section of an invariant map -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry

namespace Langlands.GroupScheme.ActionStabilizer

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S} (b : SchemeAction G Z)

/-- The orbit of the family `ε`, with values in the original action space. -/
def sectionOrbit (ε : C ⟶ Z) : G.X ⊗ C ⟶ Z :=
  b.act (fst G.X C) (snd G.X C ≫ ε)

/-- Remember the group element and the parameter of a stabilizer at `ε`. -/
def sectionStabIncl (ε : C ⟶ Z) : pullback (stabProj b) ε ⟶ G.X ⊗ C :=
  lift (pullback.fst (stabProj b) ε ≫ stabGroup b) (pullback.snd (stabProj b) ε)

/-- The stabilizer over a section of an invariant map is the base change of
the orbit map along that section. In particular a smooth orbit map gives a
smooth family of stabilizer group schemes. -/
def SectionOrbitStabilizerStatement : Prop :=
  ∀ {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S} (b : SchemeAction G Z)
    (χ : Z ⟶ C) (ε : C ⟶ Z), b.hom ≫ χ = snd G.X Z ≫ χ → ε ≫ χ = 𝟙 C →
      IsPullback (sectionStabIncl b ε) (pullback.snd (stabProj b) ε) (sectionOrbit b ε) ε ∧
      (Smooth (sectionOrbit b ε).left →
        Smooth ((GroupScheme.baseChange ε.left).obj (stabilizerGroup b)).X.hom)

end Langlands.GroupScheme.ActionStabilizer
