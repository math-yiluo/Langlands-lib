import Langlands.GroupScheme.SectionExtensionEquivariance

/-! # Lifting a commuting action to the stabilizer of a section -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer

variable {S : Scheme.{u}} {G H : GroupScheme S} {C Z T : Over S}

/-- A point of a group over `C` viewed over the ground scheme. -/
def totalPoint {J : GroupScheme C.left} (c : T ⟶ C) (j : Over.mk c.left ⟶ J.X) :
    T ⟶ (Over.map C.hom).obj J.X :=
  Over.homMk j.left (by
    change j.left ≫ J.X.hom ≫ C.hom = T.hom
    rw [← Category.assoc, j.w]
    exact c.w)

/-- The action covers the one on the base, acts by group homomorphisms
between fibres, and preserves the element of the ambient group obtained
by evaluating the comparison on the simultaneously translated point. -/
def IsSectionScaling (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z)
    (f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b)
    (a : SchemeAction H Z) (d : SchemeAction H C)
    (σ : SchemeAction H ((Over.map C.hom).obj (fibreGroup b ε).X)) : Prop :=
  let J := fibreGroup b ε
  (∀ {T : Over S} (h : T ⟶ H.X) (j : T ⟶ (Over.map C.hom).obj J.X),
    σ.act h j ≫ basePoint J.X = d.act h (j ≫ basePoint J.X)) ∧
  (∀ {T : Over S} (h : T ⟶ H.X) (c : T ⟶ C),
    ∃ e : (Over.mk c.left ⟶ J.X) →* (Over.mk (d.act h c).left ⟶ J.X),
      ∀ j, (σ.act h (totalPoint (J := J) c j)).left = (e j).left) ∧
  ∀ {T : Over S} (h : T ⟶ H.X) (x : T ⟶ Z) (j : T ⟶ (Over.map C.hom).obj J.X)
    (hj : j.left ≫ J.X.hom = x.left ≫ χ.left)
    (hj' : (σ.act h j).left ≫ J.X.hom = (a.act h x).left ≫ χ.left),
    sectionValue b χ ε f (a.act h x) (σ.act h j).left hj' = sectionValue b χ ε f x j.left hj

/-- A flat group acting compatibly on the action space and the parameter
space lifts uniquely to the section group, without preserving the section. -/
def SectionScalingStatement : Prop :=
  ∀ {S : Scheme.{u}} {G H : GroupScheme S} {Z C : Over S}
    [Flat H.X.hom] [IsSeparated G.X.hom]
    (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z)
    [Flat (fibreGroup b ε).X.hom] [IsSchemeTheoreticallyDominant (sectionOrbit b ε).left]
    [QuasiCompact (sectionOrbit b ε).left] (U : Z.left.Opens),
    b.hom ≫ χ = snd G.X Z ≫ χ → ε ≫ χ = 𝟙 C → Set.range (sectionOrbit b ε).left ⊆ U →
    ∀ (f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b),
    IsSectionExtension b χ ε U f → IsEquivariantExtension b χ ε f →
    ∀ (a : SchemeAction H Z) (d : SchemeAction H C),
    (∀ {T : Over S} (h : T ⟶ H.X) (g : T ⟶ G.X) (x : T ⟶ Z),
      a.act h (b.act g x) = b.act g (a.act h x)) →
    (∀ {T : Over S} (h : T ⟶ H.X) (x : T ⟶ Z), a.act h x ≫ χ = d.act h (x ≫ χ)) →
    ∃! σ : SchemeAction H ((Over.map C.hom).obj (fibreGroup b ε).X),
      IsSectionScaling b χ ε f a d σ

end Langlands.GroupScheme.ActionStabilizer
