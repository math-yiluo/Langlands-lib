import Langlands.GroupScheme.SectionExtensionEquivariance

/-! # Functoriality of the comparison under changes of frame -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C T : Over S}

/-- Evaluate the comparison on an ambient group element fixing the
section at the invariant of `x`. -/
def sectionAt (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z)
    (f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b)
    (x : T ⟶ Z) (g : T ⟶ G.X) (hg : b.act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε) : T ⟶ G.X :=
  let c := x ≫ χ
  let j := stabLift b g (c ≫ ε) (by simpa only [c, Category.assoc] using hg)
  sectionValue b χ ε f x
    (pullback.lift j.left c.left (congrArg Over.Hom.left (stabLift_stabProj b g (c ≫ ε) _)))
    (pullback.lift_snd _ _ _)

/-- For the equivariant extension from a schematically dense section orbit,
an endomorphism intertwining the actions and preserving the section retraction
commutes with evaluation in the ambient group. -/
def SectionFunctorialityStatement : Prop :=
  ∀ {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S}
    [IsSeparated G.X.hom] (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z)
    [Flat (fibreGroup b ε).X.hom] [IsSchemeTheoreticallyDominant (sectionOrbit b ε).left]
    [QuasiCompact (sectionOrbit b ε).left] (U : Z.left.Opens),
    b.hom ≫ χ = snd G.X Z ≫ χ → ε ≫ χ = 𝟙 C → Set.range (sectionOrbit b ε).left ⊆ U →
    ∀ (f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b),
    IsSectionExtension b χ ε U f → IsEquivariantExtension b χ ε f →
    ∀ (α : G ⟶ G) (v : Z ⟶ Z),
    (∀ {T : Over S} (g : T ⟶ G.X) (x : T ⟶ Z),
      b.act (g ≫ α.hom.hom) (x ≫ v) = b.act g x ≫ v) →
    v ≫ χ ≫ ε = χ ≫ ε ≫ v →
    ∀ {T : Over S} (x : T ⟶ Z) (g : T ⟶ G.X) (hg : b.act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε),
      ∃ hg' : b.act (g ≫ α.hom.hom) ((x ≫ v) ≫ χ ≫ ε) = (x ≫ v) ≫ χ ≫ ε,
        sectionAt b χ ε f (x ≫ v) (g ≫ α.hom.hom) hg' = sectionAt b χ ε f x g hg ≫ α.hom.hom

end Langlands.GroupScheme.ActionStabilizer
