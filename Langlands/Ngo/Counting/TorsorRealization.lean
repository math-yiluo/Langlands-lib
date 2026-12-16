import Langlands.Ngo.Counting.TorsorDescent

/-! # Effective descent of twisted points and their arrows in fppf sheaves -/

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint PresheafTorsor
open Langlands.AlgebraicGeometry.PointTopology Langlands.ProfiniteCohomology

universe u

/-- The label `h` such that `h` acting on the transported section gives the
chosen target section. -/
noncomputable def sectionLabel (k : Type u) [Field k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
    {X : Over (Spec (CommRingCat.of k))} [a : SchemeAction G.toGrp X]
    {A B : QuotientObject G.toGrp X} (x : GeoSection k G A) (y : GeoSection k G B)
    (f : A ⟶ B) : geometricPoints k G :=
  B.P.action.diff (f.e.hom.app _ x) y

/-- Continuous cocycles equipped with a compatible point are effective.
The labels identify arrows with changes of trivialization. -/
def TorsorRealizationStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType G.X.hom] [IsSmoothRep (pointModule k G)]
    (X : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom]
    [a : SchemeAction G.toGrp X],
    letI := geometricAction k G a
    (∀ (m : RingPoint k X (AlgebraicClosure k)) (z : pointCocycles k G),
      (∀ g, cocycleValue k G z g • RingPoint.coefficientEquiv X g m = m) →
      ∃ (A : QuotientObject G.toGrp X) (x : GeoSection k G A),
        sectionPoint k G A x = m ∧ ∀ g, sectionTwist k G A x g = cocycleValue k G z g) ∧
    ∀ (A B : QuotientObject G.toGrp X) (x : GeoSection k G A) (y : GeoSection k G B),
      ∃ e : (A ⟶ B) ≃ {h : geometricPoints k G //
        h • sectionPoint k G A x = sectionPoint k G B y ∧
        ∀ g, sectionTwist k G B y g = h * sectionTwist k G A x g * (g • h)⁻¹},
        ∀ f, (e f).val = sectionLabel k G x y f

end Langlands.Ngo.Counting
