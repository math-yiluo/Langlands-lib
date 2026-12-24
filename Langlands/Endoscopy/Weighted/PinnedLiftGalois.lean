import Langlands.Endoscopy.Weighted.KostantCorrection
import Langlands.Endoscopy.Weighted.KostantGalois

/-! # Galois transport of pinned simple lifts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

local instance pinnedLiftBaseChangeAffine {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

/-- Coefficient transport by an automorphism preserving a Galois pinning
carries the pinned lift `x_a(1) x_{-a}(-1) x_a(1)` of a simple reflection to
the pinned lift at the image simple root. -/
def PinnedLiftGaloisStatement : Prop :=
  ∀ {F : Type u} [Field F] {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] (P : GaloisPinningData F (SeparableClosure F) M)
    (m : KostantRootMaps P.toSplitPinning (fun _ => 1)),
    IsUnit (Nat.card P.toSplitPinning.rootDatum.weylGroup : SeparableClosure F) →
    ∀ (σ : Gal(SeparableClosure F/F)) (h : KostantGalois.PreservesPinning σ P)
      (a : P.toSplitPinning.base.support),
      KostantGalois.point σ (m.simpleLift a) =
        m.simpleLift ⟨(P.galoisAction σ).indexEquiv a, (h.based a).mp a.property⟩

end Langlands.Endoscopy.Weighted
