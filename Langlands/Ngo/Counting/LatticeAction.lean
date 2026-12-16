import Langlands.Ngo.Counting.LatticeGroup
import Langlands.Ngo.Counting.FreeQuotient

/-! # Descent of an action and its twisted groupoid through a lattice quotient -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupoidCardinality

universe u w

/-- Equivariance of a map over a homomorphism, on all scheme tests. -/
def IsActionMap {S : Scheme.{u}} {G Q : GroupScheme S} {X Y : Over S}
    (a : SchemeAction G X) (b : SchemeAction Q Y) (q : G ⟶ Q) (π : X ⟶ Y) : Prop :=
  ∀ (T : Over S) (g : T ⟶ G.X) (x : T ⟶ X),
    a.act g x ≫ π = b.act (g ≫ q.hom.hom) (x ≫ π)

/-- The action descends uniquely to represented quotients. Projection of
points, twists and labels induces an equivalence preserving weighted counts. -/
def LatticeActionStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G Q : CommGroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType Q.X.hom]
    (L : DiscreteSubgroup k G) (q : G.toGrp ⟶ Q.toGrp), IsGroupQuotient L q →
    ∀ (X Y : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom]
      (a : SchemeAction G.toGrp X) (π : X ⟶ Y),
      HasQuasiCompactGeometricStabilizers k G a → IsOrbitQuotient L a π →
      ∃ b : SchemeAction Q.toGrp Y, IsActionMap a b q π ∧
        (∀ b', IsActionMap a b' q π → b' = b) ∧
        letI := geometricAction k G a
        letI := geometricAction k Q b
        let f := geometricHom k G Q q
        ∃ e : SchemeTwists k G a ≌ SchemeTwists k Q b,
          (∀ x, (e.functor.obj x).back.point = geometricMap k π x.back.point ∧
            (e.functor.obj x).back.twist = f x.back.twist) ∧
          (∀ x y (h : x ⟶ y), (e.functor.map h).hom = f h.hom) ∧
          ∀ hQ : IsFinite (SchemeTwists k Q b), ∃ hG : IsFinite (SchemeTwists k G a),
            ∀ (K : Type w) [Field K] [CharZero K] (v : Weight (SchemeTwists k Q b) K),
              weightedCard hG (v.pullback e.functor) = weightedCard hQ v

end Langlands.Ngo.Counting
