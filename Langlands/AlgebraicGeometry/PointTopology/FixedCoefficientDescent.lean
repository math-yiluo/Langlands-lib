import Langlands.AlgebraicGeometry.PointTopology.SchemePoints
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Descent of scheme points and integral extensions along fixed subrings -/

namespace Langlands.AlgebraicGeometry.PointTopology

open CategoryTheory _root_.AlgebraicGeometry

universe u v

/-- If the image of a coefficient map is the joint fixed ring of a family
of endomorphisms of a local ring, the same holds for points. In a compatible
square, extension of points into a separated scheme can be tested upstairs. -/
def FixedCoefficientDescentStatement : Prop :=
  ∀ {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [IsLocalRing T]
    [Algebra R S] [Algebra R T] (f : S →ₐ[R] T), Function.Injective f →
    ∀ {ι : Type v} (σ : ι → T →ₐ[R] T), (∀ z, z ∈ Set.range f ↔ ∀ i, σ i z = z) →
    ∀ X : Over (Spec (CommRingCat.of R)),
      (∀ p : RingPoint R X T, p ∈ Set.range (RingPoint.changeRing f) ↔
        ∀ i, p.changeRing (σ i) = p) ∧
      ∀ [_root_.IsReduced T] [IsSeparated X.hom] {F E : Type u}
        [CommRing F] [CommRing E] [_root_.IsReduced F] [Algebra R F] [Algebra R E]
        (a : S →ₐ[R] F) (b : T →ₐ[R] E) (j : F →ₐ[R] E), Function.Injective b →
        Function.Injective j → b.comp f = j.comp a →
        ∀ τ : ι → E →ₐ[R] E, (∀ i, (τ i).comp b = b.comp (σ i)) →
          (∀ i, (τ i).comp j = j) →
          ∀ p : RingPoint R X F, p ∈ Set.range (RingPoint.changeRing a) ↔
            p.changeRing j ∈ Set.range (RingPoint.changeRing b)

end Langlands.AlgebraicGeometry.PointTopology
