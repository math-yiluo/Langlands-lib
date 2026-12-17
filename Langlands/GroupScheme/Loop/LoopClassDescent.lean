import Langlands.GroupScheme.Loop.CosetMap
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! # Effective descent of framed classes represented by loops -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.Loop

/-- A loop over a faithfully flat extension of Noetherian coefficient algebras
whose framed class agrees on every overlap descends as a framed class. -/
def LoopClassDescentStatement : Prop :=
  ∀ {K : Type u} [Field K] (G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [Smooth G.X.hom] [IsAffineHom G.X.hom] {A B : CommAlgCat.{u} (CommRingCat.of K)}
    [IsNoetherianRing A] [IsNoetherianRing B] (ι : A ⟶ B),
    ι.hom.toRingHom.FaithfullyFlat → ∀ g : (loop G).obj B,
      let y : Grassmannian G B := Quotient.mk _ (ofLoop G g)
      (∀ (C : CommAlgCat.{u} (CommRingCat.of K)) (a b : B ⟶ C), ι ≫ a = ι ≫ b →
        mapGrassmannian G a y = mapGrassmannian G b y) →
      ∃ x : Grassmannian G A, mapGrassmannian G ι x = y

end Langlands.GroupScheme.Loop
