import Langlands.Endoscopy.Weighted.DiagramRootDescent
import Langlands.Endoscopy.Weighted.DiagramLeviRoots

/-! # Inflation of the finite root chart to a larger splitting field -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard LieTorusTwist
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] {L K : Type}
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}

namespace DiagramRootChart
variable [Field L] [Field K] [Algebra F L] [Algebra F K] [Algebra L K]
  [IsScalarTower F L K] [IsGalois F L]
  (R : DiagramRootChart C L S)
  (h : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp)

/-- Extend the characters and act via restriction to the given splitting field. -/
def inflate (K : Type) [Field K] [Algebra F K] [Algebra L K] [IsScalarTower F L K]
    (h : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp) :
    DiagramRootChart C K S where
  coord := R.coord.trans (extendCharacters K h)
  act := R.act.comp (galoisMap F L K)
  dual := by
    intro σ χ y
    change D'.datum.toLinearMap (R.coord.symm ((extendCharacters K h).symm
      (characterLattice.galoisRepresentation F K S σ (extendCharacters K h (R.coord χ)))))
        (T.π (C.g y)) = D'.datum.toLinearMap χ (T.π (C.g (R.act (galoisMap F L K σ⁻¹) y)))
    rw [← extendCharacters_galois, AddEquiv.symm_apply_apply, map_inv]
    exact R.dual _ χ y
  norms := R.norms
  period := R.period

private theorem equal {V W : DiagramRootChart C K S}
    (hc : V.coord = W.coord) (ha : V.act = W.act) : V = W := by
  cases V
  cases W
  cases hc
  cases ha
  rfl

variable [IsGalois F K]

theorem descend_inflate : (R.inflate K h).descend h = R := by
  apply equal
  · exact AddEquiv.ext fun χ => (extendCharacters K h).symm_apply_apply (R.coord χ)
  apply MonoidHom.ext
  intro σ
  obtain ⟨τ, rfl⟩ := DiagramPinned.restriction_surjective F L K σ
  exact (R.inflate K h).restrictedAction_apply h τ

theorem inflate_descend (V : DiagramRootChart C K S) : (V.descend h).inflate K h = V := by
  exact equal (AddEquiv.ext (V.descend_coord h)) (MonoidHom.ext (V.descend_act h))

end DiagramRootChart

variable [NormedField L] [Algebra F L] [IsGalois F L]
  {R : DiagramRootChart C L S}

/-- The inclusion of Levi roots, their coroots and all barred matches are unchanged. -/
def DiagramLeviRoots.inflate (c : DiagramLeviRoots R) (K : Type) [NormedField K]
    [Algebra F K] [Algebra L K] [IsScalarTower F L K]
    (h : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp) :
    DiagramLeviRoots (R.inflate K h) where
  idx := c.idx
  root := c.root
  coroot := c.coroot
  symmetric := by
    rintro j ⟨σ, hσ⟩
    exact c.symmetric j ⟨galoisMap F L K σ, hσ⟩
  mate := c.mate
  mate_matches := c.mate_matches

end Langlands.Endoscopy.Weighted
