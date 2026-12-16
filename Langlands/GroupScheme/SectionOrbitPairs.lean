import Langlands.GroupScheme.SectionOrbitStabilizer

/-! # Pairs in a fibre of an invariant morphism -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry

namespace Langlands.GroupScheme.ActionStabilizer

/-- A translate and its source, viewed in the same fibre of `χ`. -/
def actionPair {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S}
    (b : SchemeAction G Z) (χ : Z ⟶ C) (hχ : b.hom ≫ χ = snd G.X Z ≫ χ) :
    G.X ⊗ Z ⟶ pullback χ χ :=
  pullback.lift b.hom (snd G.X Z) hχ

/-- A smooth surjective quasi-compact orbit map from a section gives
a smooth surjective family of transporters between points in one fibre. -/
def SectionOrbitPairsStatement : Prop :=
  ∀ {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S} (b : SchemeAction G Z)
    (χ : Z ⟶ C) (ε : C ⟶ Z) (hχ : b.hom ≫ χ = snd G.X Z ≫ χ), ε ≫ χ = 𝟙 C →
      Smooth (sectionOrbit b ε).left → Surjective (sectionOrbit b ε).left →
      QuasiCompact (sectionOrbit b ε).left →
      Smooth (actionPair b χ hχ).left ∧ Surjective (actionPair b χ hχ).left

end Langlands.GroupScheme.ActionStabilizer
