import Langlands.GroupScheme.Loop.Lattice
import Langlands.GroupScheme.Loop.Framed
import Langlands.GroupScheme.GeneralLinear

/-! # Natural lattice description of the general linear affine Grassmannian -/

open CategoryTheory

universe u

namespace Langlands.GroupScheme.Loop

/-- Disc torsors with punctured-disc section up to framed isomorphism correspond to lattices.
The inverse bijections take pullback to the disc span of coefficient images. -/
def LatticeComparisonStatement : Prop :=
  ∀ (k : CommRingCat.{u}) (r : ℕ),
    let G := GeneralLinear.groupScheme (Fin r) (CommRingCat.of (PowerSeries k))
    ∃ e : ∀ A : CommAlgCat.{u} k, Lattice r A ≃ Grassmannian G A,
      ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (x : Grassmannian G A),
        ((e B).symm (mapGrassmannian G f x)).val =
          Lattice.extend f.hom.toRingHom ((e A).symm x).val

end Langlands.GroupScheme.Loop
