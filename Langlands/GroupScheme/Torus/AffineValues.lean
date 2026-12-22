import Langlands.GroupScheme.Torus.AffineCharacterAction
import Langlands.GroupScheme.Lie.BaseChange

/-! # Coordinate values of affine points and descent of coefficients -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.AffineCoordinates

/-- The set of values of all regular functions at a point with coefficients in `A`. -/
def values {R : Type u} [CommRing R] (G : GroupScheme (Spec (CommRingCat.of R)))
    [IsAffine G.X.left] {A : Type u} [CommRing A] [Algebra R A] (x : Lie.AffinePoints G A) :
    Set A :=
  Set.range ((pointEquiv G (CommAlgCat.of R A)).symm x).hom

/-- Coordinate values detect whether an affine point descends along a coefficient
inclusion. Containment in a subalgebra is independent of changing the base
provided that the subalgebra contains the new scalars. -/
def AffineValuesStatement : Prop :=
  ∀ (R : Type u) [CommRing R] (G : GroupScheme (Spec (CommRingCat.of R)))
    [IsAffine G.X.left] (A : Type u) [CommRing A] [Algebra R A] (x : Lie.AffinePoints G A),
    values G x = Set.range (Spec.preimage (x.left ≫ G.X.left.toSpecΓ)).hom ∧
    (∀ (D : Type u) [CommRing D] [Algebra R D] (f : A →ₐ[R] D),
      values G (Lie.affineMap G f x) = f '' (values G x)) ∧
    (∀ (C : Type u) [CommRing C] [Algebra R C] (f : C →ₐ[R] A), Function.Injective f →
      (x ∈ Set.range (Lie.affineMap G f) ↔ values G x ⊆ Set.range f)) ∧
    ∀ (S : Type u) [CommRing S] [Algebra R S] [Algebra S A] [IsScalarTower R S A]
      [IsAffine ((GroupScheme.baseChange (algebraBaseMap R S)).obj G).X.left]
      (B : Subalgebra S A),
      let H := (GroupScheme.baseChange (algebraBaseMap R S)).obj G
      values H ((Lie.affineBaseChangeEquiv R S G A).symm x) ⊆ (B : Set A) ↔
        values G x ⊆ (B : Set A)

end Langlands.GroupScheme.AffineCoordinates
