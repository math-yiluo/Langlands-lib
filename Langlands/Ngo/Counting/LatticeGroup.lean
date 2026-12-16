import Langlands.Ngo.Counting.LatticeOrbit
import Langlands.GroupTheory.ComponentLattice

/-! # The group quotient by a discrete subgroup and its neutral component -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupTheory

universe u

variable {k : Type u} [Field k] {G Q : CommGroupScheme (Spec (CommRingCat.of k))}

/-- The quotient homomorphism represents the fppf quotient for translation. -/
def IsGroupQuotient (L : DiscreteSubgroup k G) (q : G.toGrp ⟶ Q.toGrp) : Prop :=
  IsOrbitQuotient L (ModObj.regular G.X) q.hom.hom

/-- The map on geometric points induced by a group homomorphism. -/
noncomputable def geometricHom (k : Type u) [Field k]
    (G Q : CommGroupScheme (Spec (CommRingCat.of k))) (q : G.toGrp ⟶ Q.toGrp) :
    geometricPoints k G →* geometricPoints k Q :=
  affinePointsTarget G.toGrp q (CommAlgCat.of k (AlgebraicClosure k))

/-- Quotienting by a discrete torsion-free subgroup preserves the neutral group
and divides the component group by the image of the subgroup. -/
def LatticeGroupStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType G.X.hom] (L : DiscreteSubgroup k G)
    (Q : CommGroupScheme (Spec (CommRingCat.of k))) [LocallyOfFiniteType Q.X.hom]
    (q : G.toGrp ⟶ Q.toGrp), IsGroupQuotient L q →
    let c := componentProjection k G
    let σ := geometricFrobeniusOnPoints k G.toGrp
    let f := geometricHom k G Q q
    Etale q.hom.hom.left ∧ Surjective q.hom.hom.left ∧
    Function.Surjective f ∧ f.ker = L.points ∧
    (∃ e : finiteTypeIdentityComponent G.toGrp ≅ finiteTypeIdentityComponent Q.toGrp,
      e.hom ≫ finiteTypeIdentityComponentι Q.toGrp = finiteTypeIdentityComponentι G.toGrp ≫ q) ∧
    (∃ r : componentGroup k G →* componentGroup k Q,
      Function.Surjective r ∧ r.ker = L.points.map c ∧
      ∀ g, r (c g) = componentProjection k Q (f g)) ∧
    (QuasiCompact Q.X.hom ↔ IsComponentLattice c σ L.points)

end Langlands.Ngo.Counting
