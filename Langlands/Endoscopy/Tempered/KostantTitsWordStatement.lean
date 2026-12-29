import Langlands.Endoscopy.Weighted.KostantCorrection
import Langlands.Endoscopy.TransferFactor.TitsSection
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints

/-! # Tits representatives in the Kostant correction -/

namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

set_option maxHeartbeats 1000000 in
/-- When the pinning for the principal triple includes the coefficients
of the principal expansion, the lifts in the Kostant correction are the
Tits representatives of the pinning before this rescaling. -/
def KostantTitsWordStatement : Prop :=
  ∀ {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] (q : SplitPinning G)
    (t : RootPinning q.inclusion q.rootDatum q.base) (c : q.base.support → ℤ),
    (∀ a, IsUnit (c a : K)) →
    (∀ a, t.rootVector a = (c a : K) • q.pinning.rootVector a) →
    let p : SplitPinning G := {q with pinning := t}
    ∀ r : KostantRootMaps p c, ∀ w L, IsReducedSimpleWord p w L →
      ∃ n, IsTitsElement q w n ∧
        (Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso K).hom ≫ n =
          (L.map r.simpleLift).prod

end Langlands.Endoscopy.Tempered
