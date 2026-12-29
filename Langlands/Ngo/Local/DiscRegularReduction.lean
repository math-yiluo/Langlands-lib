import Langlands.Ngo.LieRegular
import Langlands.Ngo.ChevalleyRestriction
import Langlands.Ngo.ToralDilation
import Mathlib.RingTheory.PowerSeries.Order

/-! # Regular reduction at discriminant order at most one -/

universe u
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme

namespace Langlands.Ngo.Local

/-- Every integral Lie element with discriminant of order at most one
belongs to the regular open over the whole disc, including its closed point. -/
def DiscRegularReductionStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum},
    GoodCharacteristic k p.base → Lie.RepresentsAdjoint G b → IsCharacteristicMap p χ →
    ∀ (Y : Additive (lieKernel G (PowerSeries K)))
      (a : toralInvariants k p.rootDatum →ₐ[k] PowerSeries K),
      Lie.vectorPoints G (PowerSeries K) Y ≫ χ = toralBasePoints k p.rootDatum _ a →
      (a (rootDiscriminant k p.rootDatum)).order ≤ 1 →
      Set.range (Lie.vectorPoints G (PowerSeries K) Y).left ⊆ lieRegular p b

end Langlands.Ngo.Local
