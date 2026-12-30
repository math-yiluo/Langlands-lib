import Langlands.Stabilization.Local.Weighted.Expansions.RegularFibre
import Langlands.Endoscopy.MW.LeviNorm

/-! # The geometric source of the norm comparison -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Endoscopy Endoscopy.SimultaneousTransfer
open scoped _root_.CategoryTheory.MonObj

universe u

set_option maxHeartbeats 1600000 in
/-- The translated kernel embedding preserves geometric strong regularity
and realizes every ambient conjugation on its image by a single twisted
conjugation on the source. -/
def NormInclusionStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F]
    {G H D : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
    (L : MW.LeviNorm.Inclusion (Iso.refl H) θ) (q : H ⟶ D),
    IsConnectedReductive G → IsConnectedReductive H → GeometricallyInner θ →
    IsTorus D → IsClosedSubgroup L.i →
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range L.i) q →
    Function.Injective L.geometric ∧
    (∀ v, ∃ g, ∀ p, (rationalTwist (geometricTwist (Iso.refl H))).conj v (L.geometric p) =
      L.geometric ((rationalTwist (geometricTwist θ)).conj g p)) ∧
    ∀ p, Nonempty (RegularModel (geometricTwist θ) p) →
      Nonempty (RegularModel (geometricTwist (Iso.refl H)) (L.geometric p))

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.NormInclusionStatement
