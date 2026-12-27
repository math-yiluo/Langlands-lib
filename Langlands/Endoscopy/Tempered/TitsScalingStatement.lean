import Langlands.Endoscopy.TransferFactor.SplittingProduct

/-! # The inversion set for the change of pinning -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

private local instance inclusionMono {K : Type u} [Field K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] (p : SplitPinning G) :
    Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono

/-- Over a field of characteristic zero, the LS representatives for a
Weyl-invariant scaling are obtained by the torus product over the inversion set. -/
def TitsScalingStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (p : SplitPinning G),
    ∃ n : p.rootDatum.weylGroup → normalizerPoints p.inclusion,
      IsCanonicalTitsSection p n ∧
      (∀ w, weylAction p.inclusion (n w) = w.val.weightEquiv) ∧
      (∀ w (g : rationalPoints G), IsTitsElement p w g ↔ g = (n w).val) ∧
      ∀ (b : p.rootIndex → Kˣ), (∀ (w : p.rootDatum.weylGroup) i, b (w.val.indexEquiv i) = b i) →
      ∀ t : RootPinning p.inclusion p.rootDatum p.base,
        (∀ a, t.rootVector a = (b a : K) • p.pinning.rootVector a) →
        let q : SplitPinning G := {p with pinning := t}
        ∀ w (g : rationalPoints G), IsTitsElement q w g ↔ g = Splitting.corrected p n b w

end Langlands.Endoscopy.Tempered
