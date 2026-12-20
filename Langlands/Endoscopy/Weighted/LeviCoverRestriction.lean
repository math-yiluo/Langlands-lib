import Langlands.Endoscopy.Weighted.DiagramLeviCover

/-! # Restriction of an ambient covering Levi along a cocharacter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

/-- Taking a further cocharacter centralizer commutes with taking
preimages in the original ambient simply connected cover. -/
def LeviCoverRestrictionStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {p n r s : DiagramPinned F K} (f : p.group ⟶ n.group),
    IsAmbientLeviCover (p := p) (n := n) f →
    ∀ (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ p.group)
      (i : r.group ⟶ p.group) (j : s.group ⟶ n.group),
      (Dynamic.centralizer χ).IsRepresentedBy i →
      (Dynamic.centralizer (χ ≫ f)).IsRepresentedBy j →
      SubgroupFunctor.range i = (SubgroupFunctor.range j).comap f ∧
      ∃! q : r.group ⟶ s.group,
        i ≫ f = q ≫ j ∧ IsAmbientLeviCover (p := r) (n := s) q

end Langlands.Endoscopy.Weighted
