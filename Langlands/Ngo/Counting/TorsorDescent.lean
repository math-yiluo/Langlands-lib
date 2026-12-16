import Langlands.Ngo.Counting.SchemeCocycle
import Langlands.GroupScheme.PresheafTorsor.Quotient

/-! # Geometric sections of quotient torsors over a finite field -/

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint PresheafTorsor
open Langlands.AlgebraicGeometry.PointTopology Langlands.ProfiniteCohomology

universe u

variable (k : Type u) [Field k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
  {X : Over (Spec (CommRingCat.of k))} [a : SchemeAction G.toGrp X]
  (A : QuotientObject G.toGrp X)

/-- A trivialization of the torsor over the chosen algebraic closure. -/
abbrev GeoSection := A.P.F.obj (op (ringTest k (AlgebraicClosure k)))

/-- The image of the section in the scheme acted upon. -/
noncomputable def sectionPoint (x : GeoSection k G A) : RingPoint k X (AlgebraicClosure k) :=
  (A.a.app _ x).down

/-- The element carrying the Galois translate of a section back to that section. -/
noncomputable def sectionTwist (x : GeoSection k G A) (g : Gal(AlgebraicClosure k/k)) :
    geometricPoints k G :=
  A.P.action.diff (A.P.F.map (ringTestMap k g.toAlgHom).op x) x

/-- Geometric sections exist and are defined over finite extensions. Their
change under the Galois action defines a continuous cocycle fixing the image. -/
def TorsorDescentStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType G.X.hom] [IsSmoothRep (pointModule k G)]
    (X : Over (Spec (CommRingCat.of k))) [a : SchemeAction G.toGrp X]
    (A : QuotientObject G.toGrp X),
    letI := geometricAction k G a
    Nonempty (GeoSection k G A) ∧ ∀ x : GeoSection k G A,
      (∃ (E : IntermediateField k (AlgebraicClosure k)) (_ : FiniteDimensional k E)
        (y : A.P.F.obj (op (ringTest k E))), A.P.F.map (ringTestMap k E.val).op y = x) ∧
      (∃! z : pointCocycles k G, ∀ g, cocycleValue k G z g = sectionTwist k G A x g) ∧
      ∀ g, sectionTwist k G A x g • RingPoint.coefficientEquiv X g (sectionPoint k G A x) =
        sectionPoint k G A x

end Langlands.Ngo.Counting
