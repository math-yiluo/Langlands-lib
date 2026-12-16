import Langlands.Ngo.Counting.TorsorRealization

/-! # Rational quotient objects as Frobenius-twisted geometric points -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint PresheafTorsor
open Langlands.GroupoidCardinality Langlands.ProfiniteCohomology

universe u

/-- Evaluating the section cocycle at geometric Frobenius identifies the
quotient groupoid with the groupoid of twists. Its continuous cohomology
class is independent of the chosen section. -/
def QuotientTwistsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType G.X.hom] (X : Over (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType X.hom] [a : SchemeAction G.toGrp X],
    HasQuasiCompactGeometricStabilizers k G a →
    ∃ hs : IsSmoothRep (pointModule k G),
      letI := hs
      letI := geometricAction k G a
      let σ := FiniteField.geometricFrobenius k (AlgebraicClosure k)
      ∃ (s : ∀ A : QuotientObject G.toGrp X, GeoSection k G A)
        (e : QuotientObject G.toGrp X ≌ SchemeTwists k G a)
        (cl : Weight (QuotientObject G.toGrp X) (pointH1 k G)),
        (∀ A, (e.functor.obj A).back.point = sectionPoint k G A (s A) ∧
          (e.functor.obj A).back.twist = sectionTwist k G A (s A) σ) ∧
        (∀ A B (f : A ⟶ B), (e.functor.map f).hom = sectionLabel k G (s A) (s B) f) ∧
        ∀ A (x : GeoSection k G A), ∃ z : pointCocycles k G,
          (∀ g, cocycleValue k G z g = sectionTwist k G A x g) ∧ cl.val A = pointClass k G z

end Langlands.Ngo.Counting
