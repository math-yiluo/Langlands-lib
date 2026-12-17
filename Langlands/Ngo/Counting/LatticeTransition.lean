import Langlands.Ngo.Counting.LatticeAction
import Langlands.Ngo.Counting.LatticeRefinement

/-! # Equivariance and the kernel of a lattice transition -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint

universe u

/-- On each test scheme, the kernel acts simply transitively on pairs
of sections with the same image. -/
def IsKernelTorsor {S : Scheme.{u}} {Q' Q : GroupScheme S} {Y' Y : Over S}
    (b' : SchemeAction Q' Y') (f : Q' ⟶ Q) (r : Y' ⟶ Y) : Prop :=
  Etale r.left ∧ Surjective r.left ∧
  ∀ (T : Over S) (y : T ⟶ Y'),
    (∀ d : T ⟶ Q'.X, d ≫ f.hom.hom = 1 → b'.act d y ≫ r = y ≫ r) ∧
    ∀ z : T ⟶ Y', y ≫ r = z ≫ r →
      ∃! d : T ⟶ Q'.X, d ≫ f.hom.hom = 1 ∧ b'.act d y = z

/-- A refinement gives a finite étale comparison of quotient groups.
Its geometric kernel is the kernel on components, and its action makes
the corresponding comparison of orbit spaces a torsor. -/
def LatticeTransitionStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G Q' Q : CommGroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType Q'.X.hom] [LocallyOfFiniteType Q.X.hom]
    (L' L : DiscreteSubgroup k G), L'.points ≤ L.points →
    (L'.points.subgroupOf L.points).FiniteIndex →
    ∀ (q' : G.toGrp ⟶ Q'.toGrp) (q : G.toGrp ⟶ Q.toGrp),
      IsGroupQuotient L' q' → IsGroupQuotient L q →
      (∃! f : Q'.toGrp ⟶ Q.toGrp, q' ≫ f = q) ∧
      ∀ f : Q'.toGrp ⟶ Q.toGrp, q' ≫ f = q →
        IsFinite f.hom.hom.left ∧ Etale f.hom.hom.left ∧ Surjective f.hom.hom.left ∧
        (let h := geometricHom k Q' Q f
         let c' := componentProjection k Q'
         ∃ u : componentGroup k Q' →* componentGroup k Q,
           Function.Surjective u ∧ (∀ g, u (c' g) = componentProjection k Q (h g)) ∧
           Function.Injective (c'.comp h.ker.subtype) ∧ h.ker.map c' = u.ker) ∧
        ∀ (X Y' Y : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom]
          (a : SchemeAction G.toGrp X) (b' : SchemeAction Q'.toGrp Y')
          (b : SchemeAction Q.toGrp Y) (π' : X ⟶ Y') (π : X ⟶ Y) (r : Y' ⟶ Y),
          HasQuasiCompactGeometricStabilizers k G a →
          IsOrbitQuotient L' a π' → IsOrbitQuotient L a π →
          IsActionMap a b' q' π' → IsActionMap a b q π → π' ≫ r = π →
          IsActionMap b' b f r ∧ IsKernelTorsor b' f r

end Langlands.Ngo.Counting
