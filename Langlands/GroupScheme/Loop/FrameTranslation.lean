import Langlands.GroupScheme.Loop.CosetMap

/-! # Left translation of framed disc torsors by loops -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

variable {k : CommRingCat.{u}} {G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
    {A : CommAlgCat.{u} k}

/-- Keep the disc torsor and act on its section over the puncture by a loop. -/
def Framed.reframe (g : (loop G).obj A) (x : Framed G A) : Framed G A where
  P := x.P
  frame := (loopEquiv G A).symm g • x.frame

/-- Translation descends because every torsor isomorphism preserves the left action. -/
def translate (g : (loop G).obj A) : Grassmannian G A → Grassmannian G A :=
  Quotient.map' (Framed.reframe g) (by
    intro x y h
    obtain ⟨e, he⟩ := h
    exact ⟨e, (e.equivariant _ _).trans (congrArg ((loopEquiv G A).symm g • ·) he)⟩)

/-- The translation action respects coefficient extension and the loop coset map.
A loop over the ground ring induces a natural endomorphism of the Grassmannian. -/
def FrameTranslationStatement : Prop :=
  ∀ {k : CommRingCat.{u}} (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))),
    (∀ (A : CommAlgCat.{u} k) (g h : (loop G).obj A) (x : Grassmannian G A),
      translate (G := G) (A := A) 1 x = x ∧ translate (g * h) x = translate g (translate h x) ∧
      ∀ {B : CommAlgCat.{u} k} (f : A ⟶ B),
        mapGrassmannian G f (translate g x) = translate ((loop G).map f g) (mapGrassmannian G f x)) ∧
    (∀ [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
      (A : CommAlgCat.{u} k) (g h : (loop G).obj A),
      translate g (ofCoset G A (QuotientGroup.mk h)) = ofCoset G A (QuotientGroup.mk (g * h))) ∧
    (∀ g : (loop G).obj (CommAlgCat.of k k),
      ∃ α : grassmannian G ⟶ grassmannian G, ∀ (A : CommAlgCat.{u} k) (x : Grassmannian G A),
        α.app A x = translate ((loop G).map (CommAlgCat.ofHom (Algebra.ofId k A)) g) x)

end Langlands.GroupScheme.Loop
