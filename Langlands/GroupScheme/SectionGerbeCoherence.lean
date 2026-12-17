import Langlands.GroupScheme.SectionOrbitGerbe

/-! # Compatibility of the neutralization with changes of parameter -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.ActionStabilizer

open FppfTorsor
attribute [local instance] FppfTorsor.TwistBaseChange.action

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C R : Over S} [ModObj G.X R]

/-- Neutralization on the big site of `C`, including natural frame maps and
restriction isomorphisms compatible with identity and composition. -/
structure SectionGerbeCoherence (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z)
    (i : R ⟶ Z) (s : C ⟶ R) where
  F : ∀ X : Over C.left,
    Fiber (fibreGroup b ε) X ⥤ QuotientObject.Fiber G R ((Over.map C.hom).obj X)
  full : ∀ X, (F X).Full
  faithful : ∀ X, (F X).Faithful
  image : ∀ X A, (F X).essImage A ↔ OverParameter χ i (basePoint X) A
  j : ∀ X (Q : Fiber (fibreGroup b ε) X), Q.X ⟶ ((F X).obj Q).P.X
  frame : ∀ X Q, IsFrameMap (sectionGroupInclusion b ε (basePoint X))
    (orbitPoint s (basePoint X)) Q ((F X).obj Q) (j X Q)
  natural : ∀ X {Q L : Fiber (fibreGroup b ε) X} (a : Q ⟶ L),
    a.iso.hom ≫ j X L = j X Q ≫ ((F X).map a).e.iso.hom
  compare : ∀ {X Y : Over C.left} (f : X ⟶ Y),
    reindex (fibreGroup b ε) f ⋙ F X ≅
      F Y ⋙ QuotientObject.reindex G R ((Over.map C.hom).map f)
  compare_frame : ∀ {X Y : Over C.left} (f : X ⟶ Y) (Q : Fiber (fibreGroup b ε) Y),
    (j X ((reindex (fibreGroup b ε) f).obj Q)).left ≫ ((compare f).hom.app Q).e.iso.hom.left ≫
      projection G ((Over.map C.hom).map f) ((F Y).obj Q).P =
      projection (fibreGroup b ε) f Q ≫ (j Y Q).left
  unit : ∀ (X : Over C.left) (Q : Fiber (fibreGroup b ε) X),
    (compare (𝟙 X)).hom.app Q ≫
      (QuotientObject.reindexId G R ((Over.map C.hom).obj X)).hom.app ((F X).obj Q) =
      (F X).map ((reindexId (fibreGroup b ε) X).hom.app Q)
  comp : ∀ {X Y W : Over C.left} (f : X ⟶ Y) (g : Y ⟶ W) (Q : Fiber (fibreGroup b ε) W),
    (F X).map ((reindexComp (fibreGroup b ε) f g).hom.app Q) ≫
        (compare (f ≫ g)).hom.app Q =
      (compare f).hom.app ((reindex (fibreGroup b ε) g).obj Q) ≫
        (QuotientObject.reindex G R ((Over.map C.hom).map f)).map ((compare g).hom.app Q) ≫
        (QuotientObject.reindexComp G R ((Over.map C.hom).map f)
          ((Over.map C.hom).map g)).hom.app ((F W).obj Q)

/-- The section gives compatible neutralizations, with arrows defined on
arbitrary schemes over the parameter scheme. -/
def SectionGerbeCoherenceStatement : Prop :=
  ∀ {S : Scheme.{u}} {G : GroupScheme S} [Smooth G.X.hom] [IsAffineHom G.X.hom]
    {Z C R : Over S} [IsSeparated Z.hom] [ModObj G.X R]
    (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z) (i : R ⟶ Z) [Mono i]
    [IsOpenImmersion i.left] (s : C ⟶ R) (p : G.X ⊗ C ⟶ R)
    [Smooth p.left] [Surjective p.left],
    (∀ {V : Over S} (g : V ⟶ G.X) (r : V ⟶ R), (g • r) ≫ i = b.act g (r ≫ i)) →
    b.hom ≫ χ = snd G.X Z ≫ χ → ε ≫ χ = 𝟙 C → s ≫ i = ε → p ≫ i = sectionOrbit b ε →
    Nonempty (SectionGerbeCoherence b χ ε i s)

end Langlands.GroupScheme.ActionStabilizer
