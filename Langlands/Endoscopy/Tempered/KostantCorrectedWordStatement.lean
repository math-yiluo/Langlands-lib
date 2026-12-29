import Langlands.Endoscopy.Weighted.KostantCorrection
import Langlands.Endoscopy.TransferFactor.SplittingPoints

/-! # From the Kostant correction to the corrected Tits representative -/

namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

private local instance {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] (q : SplitPinning G) : Mono q.inclusion.hom.hom.left :=
  q.isMaximalTorus.2.1.mono

set_option maxHeartbeats 1000000 in
/-- The full Kostant correction is a torus factor times a Tits representative
acting on characters by the prescribed Weyl element. -/
def KostantCorrectedWordStatement : Prop :=
  ∀ {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] (q : SplitPinning G)
    (t : RootPinning q.inclusion q.rootDatum q.base) (c : q.base.support → ℤ),
    (∀ a, IsUnit (c a : K)) →
    (∀ a, t.rootVector a = (c a : K) • q.pinning.rootVector a) →
    let p : SplitPinning G := {q with pinning := t}
    ∀ (r : KostantRootMaps p c) (z : RegularCartan p) (w : p.rootDatum.weylGroup) L,
      IsReducedSimpleWord p w L →
      ∃ n : normalizerPoints q.inclusion, IsTitsElement q w n.val ∧
        weylAction q.inclusion n = w.val.weightEquiv ∧
        (Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso K).hom ≫
          ((Splitting.torusPart q z.value w ≫ q.inclusion.hom.hom) * n.val) =
            r.correction z w L

end Langlands.Endoscopy.Tempered
