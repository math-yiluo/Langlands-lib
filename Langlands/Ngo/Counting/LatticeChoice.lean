import Langlands.GroupTheory.TwistCoinvariants
import Langlands.Ngo.Counting.DiscreteLattice
import Langlands.Ngo.Counting.LatticeGroupExistence
import Langlands.Ngo.Counting.LatticeRefinement

/-! # Choosing a lattice for a character of the torsion coinvariants -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupTheory

universe u v

/-- Every torsion character admits a finite-order extension. For each such
extension the intersection of the given lattice with its kernel has represented
finite type quotients of both the group and the space. -/
def LatticeChoiceStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] [Group.FG (componentGroup k G)]
    (L : DiscreteSubgroup k G) (X Y : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    (a : SchemeAction G.toGrp X) (π : X ⟶ Y),
    HasQuasiCompactGeometricStabilizers k G a → IsOrbitQuotient L a π →
    let σ := geometricFrobeniusOnPoints k G.toGrp
    let c := componentProjection k G
    IsComponentLattice c σ L.points →
    ∀ (D : Type v) [CommGroup D] (κ : CommGroup.torsion (TwistCoinvariants σ) →* D),
      (∃ χ : TwistCoinvariants σ →* D, IsOfFinOrder χ ∧ Finite χ.range ∧
        ∀ t : CommGroup.torsion (TwistCoinvariants σ), χ t.val = κ t) ∧
      ∀ χ : TwistCoinvariants σ →* D, IsOfFinOrder χ →
        (∀ t : CommGroup.torsion (TwistCoinvariants σ), χ t.val = κ t) →
        ∃ L' : DiscreteSubgroup k G,
          L'.points = L.points ⊓ (χ.comp (twistClass σ)).ker ∧
          (L'.points.subgroupOf L.points).FiniteIndex ∧ IsComponentLattice c σ L'.points ∧
          (∃ (Q' : CommGroupScheme (Spec (.of k))) (q' : G.toGrp ⟶ Q'.toGrp),
            LocallyOfFiniteType Q'.X.hom ∧ QuasiCompact Q'.X.hom ∧ IsGroupQuotient L' q') ∧
          ∃ (Y' : Over (Spec (.of k))) (π' : X ⟶ Y') (r : Y' ⟶ Y),
            LocallyOfFiniteType Y'.hom ∧ QuasiCompact Y'.hom ∧ IsOrbitQuotient L' a π' ∧
            π' ≫ r = π ∧ IsFinite r.left ∧ Etale r.left ∧ Surjective r.left ∧
            (IsSeparated Y.hom → IsSeparated Y'.hom)

end Langlands.Ngo.Counting
