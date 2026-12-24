import Langlands.Endoscopy.Weighted.KostantCorrection

/-! # Signs of word vectors of pinned simple lifts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u v

/-- Two split pinned groups over fields each containing an element `y` with `y ≠ 0`
and `1 + y ≠ 0`, whose simple roots are matched with equal Cartan integers. If two
products of pinned simple lifts carry two
pinned simple root vectors into the same root space, the two images differ by
an integral sign, and the same sign relates the corresponding images in the
other group. -/
def PinnedWordSignStatement : Prop :=
  ∀ {K : Type u} [Field K] {M : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom M.X.hom]
    {p : SplitPinning M} (m : KostantRootMaps p (fun _ => 1))
    {K' : Type v} [Field K'] {M' : GroupScheme (Spec (CommRingCat.of K'))}
    [IsAffineHom M'.X.hom] {p' : SplitPinning M'} (m' : KostantRootMaps p' (fun _ => 1))
    (b : p.base.support ≃ p'.base.support),
    (∃ y : K, y ≠ 0 ∧ 1 + y ≠ 0) → (∃ y : K', y ≠ 0 ∧ 1 + y ≠ 0) →
    (∀ a c : p.base.support,
      p.rootDatum.pairing a.val c.val = p'.rootDatum.pairing (b a).val (b c).val) →
    ∀ (w w' : List p.base.support) (i j : p.base.support),
      simpleWord p w • p.rootDatum.root i.val = simpleWord p w' • p.rootDatum.root j.val →
      ∃ ε : ℤˣ,
        adjoint M K (w.map m.simpleLift).prod (p.pinning.rootVector i) =
          (ε : ℤ) • adjoint M K (w'.map m.simpleLift).prod (p.pinning.rootVector j) ∧
        adjoint M' K' ((w.map b).map m'.simpleLift).prod (p'.pinning.rootVector (b i)) =
          (ε : ℤ) • adjoint M' K' ((w'.map b).map m'.simpleLift).prod
            (p'.pinning.rootVector (b j))

end Langlands.Endoscopy.Weighted
