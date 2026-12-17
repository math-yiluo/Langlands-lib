import Langlands.GroupScheme.SectionStabilizerExtension

/-! # Equivariance of the extension from the orbit of a section -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C T : Over S}
  (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z)

/-- Forget the base of a point of the universal stabilizer. -/
def stabilizerValue (x : T ⟶ Z) (v : T.left ⟶ (stabilizerGroup b).X.left)
    (hv : v ≫ (stabilizerGroup b).X.hom = x.left) : T ⟶ G.X :=
  Over.homMk (v ≫ (stabGroup b).left) (by
    rw [Category.assoc, (stabGroup b).w, ← (stabProj b).w, ← Category.assoc]
    exact (congrArg (· ≫ Z.hom) hv).trans x.w)

/-- Evaluate a comparison homomorphism at a point and a section group element
over its invariant, and take the resulting element of the ambient group. -/
def sectionValue (f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b)
    (x : T ⟶ Z) (j : T.left ⟶ (fibreGroup b ε).X.left)
    (hj : j ≫ (fibreGroup b ε).X.hom = x.left ≫ χ.left) : T ⟶ G.X :=
  stabilizerValue b x (pullback.lift j x.left hj ≫ f.hom.hom.left) (by
    erw [Category.assoc, f.hom.hom.w]
    exact pullback.lift_snd _ _ _)

/-- The group acts on the source through the action on the base and
on the universal stabilizer by conjugation. -/
def IsEquivariantExtension
    (f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b) : Prop :=
  ∀ {T : Over S} (g : T ⟶ G.X) (x : T ⟶ Z) (j : T.left ⟶ (fibreGroup b ε).X.left)
    (hj : j ≫ (fibreGroup b ε).X.hom = x.left ≫ χ.left)
    (hj' : j ≫ (fibreGroup b ε).X.hom = (b.act g x).left ≫ χ.left),
    sectionValue b χ ε f (b.act g x) j hj' = g * sectionValue b χ ε f x j hj * g⁻¹

/-- A comparison that extends the conjugation isomorphism over an open
containing the schematically dense section orbit is equivariant everywhere. -/
def SectionExtensionEquivarianceStatement : Prop :=
  ∀ {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S}
    [Flat G.X.hom] [IsSeparated G.X.hom] (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z)
    [Flat (fibreGroup b ε).X.hom] [IsSchemeTheoreticallyDominant (sectionOrbit b ε).left]
    [QuasiCompact (sectionOrbit b ε).left] (U : Z.left.Opens),
    b.hom ≫ χ = snd G.X Z ≫ χ → ε ≫ χ = 𝟙 C → Set.range (sectionOrbit b ε).left ⊆ U →
    ∀ f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b,
      IsSectionExtension b χ ε U f → IsEquivariantExtension b χ ε f

end Langlands.GroupScheme.ActionStabilizer
