import Langlands.Endoscopy.TransferFactor.SimpleTitsComparison
import Langlands.GroupScheme.Rational.LinkedRootOppositePairs

/-! # Simple Tits representatives for a rescaled pinning -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

/-- In characteristic zero the simple LS lift is the pinned normalizer point.
Scaling the simple root vector multiplies this lift on the left by the
corresponding coroot value. -/
def SimpleTitsScalingStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (a : p.base.support),
    (∀ n : rationalPoints G, IsSimpleTitsElement p a n ↔ n = (p.titsNormalizerPoint a).val) ∧
    ∀ (t : RootPinning p.inclusion p.rootDatum p.base) (b : Kˣ),
      t.rootVector a = (b : K) • p.pinning.rootVector a →
      let q : SplitPinning G := {p with pinning := t}
      (q.titsNormalizerPoint a).val =
        LinkedRootParametrization.cocharacterPoint p.inclusion (p.rootDatum.coroot a) b *
          (p.titsNormalizerPoint a).val

end Langlands.Endoscopy.Tempered
