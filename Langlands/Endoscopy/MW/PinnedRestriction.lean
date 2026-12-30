import Langlands.GroupScheme.Reductive.PinnedAutomorphismLift

/-! # Simultaneous restriction of pinned automorphisms along a Levi embedding -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW

/-- Normalize a full-rank embedding carrying simple roots to simple roots.
The same normalization works for every pair of pinned actions agreeing on the torus. -/
def PinnedRestrictionStatement : Prop :=
  ∀ {k : Type} [Field k] {H G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (p : SplitPinning H) (q : SplitPinning G) (j : H ⟶ G) [Mono j.hom.hom]
    (e : p.torus ≅ q.torus) (s : p.base.support → q.base.support),
    p.inclusion ≫ j = CommGroupScheme.groupHom e.hom ≫ q.inclusion →
    (∀ a, e.inv ≫ p.rootDatum.root a.val = q.rootDatum.root (s a).val) →
    ∃ c : H ≅ H, p.inclusion ≫ c.hom = p.inclusion ∧
      let i := c.hom ≫ j
      (∀ a, Lie.targetMapLinear i (CommRingCat.of k) (p.pinning.rootVector a) =
        q.pinning.rootVector (s a)) ∧
      ∀ (u : p.basedRootDatumAut) (v : q.basedRootDatumAut) (f : H ≅ H),
        f.hom ≫ i = i ≫ (q.basedRootDatumAutLift v).asIso.hom →
        p.inclusion ≫ f.hom = p.inclusion ≫ (p.basedRootDatumAutLift u).asIso.hom →
        f = (p.basedRootDatumAutLift u).asIso

end Langlands.Endoscopy.MW
