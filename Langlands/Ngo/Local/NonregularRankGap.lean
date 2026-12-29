import Langlands.Ngo.Local.NonregularBorelForm

/-! # The first possible jump in Lie centralizer dimension -/

universe u

open AlgebraicGeometry Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo.Local

/-- Over a geometric field in good characteristic, a Lie centralizer of
more than minimal dimension exceeds the rank by at least two. -/
def NonregularRankGapStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ X : Additive (lieKernel G k), Module.finrank ℤ (characterLattice p.torus) <
      Module.finrank k (LinearMap.ker (LieAlgebra.ad k _ X)) →
      Module.finrank ℤ (characterLattice p.torus) + 2 ≤
        Module.finrank k (LinearMap.ker (LieAlgebra.ad k _ X))

end Langlands.Ngo.Local
