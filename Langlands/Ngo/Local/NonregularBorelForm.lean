import Langlands.Ngo.ToralCentralizer
import Langlands.GroupScheme.Lie.FieldAlgebraLie

/-! # A missing simple coordinate for a large Lie centralizer -/

universe u

open AlgebraicGeometry Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo.Local

/-- If the Lie centralizer has dimension greater than the rank, some triangular
representative has a missing simple coordinate whose root differential vanishes
on the toral projection. -/
def NonregularBorelFormStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ X : Additive (lieKernel G k), Module.finrank ℤ (characterLattice p.torus) <
      Module.finrank k (LinearMap.ker (LieAlgebra.ad k _ X)) →
    ∃ (v : Lie.AffinePoints G k) (ξ : lieKernel p.torus.toGrp k)
      (a : p.base.support) (n : Additive (lieKernel G k)),
      adjoint G k v X = toralVector p ξ + n ∧
      (Lie.characterValue (-p.rootDatum.root a) ξ.val : DualNumber k).snd = 0 ∧
      n ∈ (⨆ i : {i : p.rootIndex // p.base.IsPos i ∧ i ≠ a.val},
        weightSpace p.inclusion (p.rootDatum.root i.val))

end Langlands.Ngo.Local
