import Langlands.AlgebraicGeometry.Picard.EquivariantLineBundle
import Langlands.AlgebraicGeometry.Picard.LineBundleDualPullback

/-! # Duals of equivariant line bundles -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.Picard

private theorem dualPullbackIso_comp_inv
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (L : LineBundle Z) :
    LineBundle.dualPullbackIso (f ≫ g) L ≪≫
        LineBundle.dualIso ((LineBundle.pullbackComp f g).app L).symm =
      ((LineBundle.pullbackComp f g).app L.dual).symm ≪≫
        (LineBundle.pullback f).mapIso (LineBundle.dualPullbackIso g L) ≪≫
          LineBundle.dualPullbackIso f ((LineBundle.pullback g).obj L) := by
  apply Iso.ext
  have h := congrArg Iso.hom (LineBundle.dualPullbackIso_composition f g L)
  simp only [Iso.trans_hom] at h
  apply (cancel_epi ((LineBundle.pullbackComp f g).app L.dual).hom).1
  apply (cancel_mono (LineBundle.dualIso ((LineBundle.pullbackComp f g).app L)).hom).1
  simpa only [Iso.trans_hom, LineBundle.dualIso_symm, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] using h.symm

namespace EquivariantLineBundle

variable {E : SchemeEquivalenceRelation.{u}}

private def dualTransport (L : EquivariantLineBundle E) {T : Scheme.{u}} (a b : T ⟶ E.U)
    (h : E.Related a b) : (LineBundle.pullback a).obj L.bundle.dual ≅
      (LineBundle.pullback b).obj L.bundle.dual :=
  LineBundle.dualPullbackIso a L.bundle ≪≫
    LineBundle.dualIso (L.transport a b h) ≪≫ (LineBundle.dualPullbackIso b L.bundle).symm

/-- The dual of a coherent equivariant line bundle has its induced transport. -/
def dual (L : EquivariantLineBundle E) : EquivariantLineBundle E where
  bundle := L.bundle.dual
  transport := dualTransport L
  transport_self a h := by
    simp [dualTransport, L.transport_self]
  transport_trans a b c hab hbc hac := by
    unfold dualTransport
    simp only [Iso.trans_assoc, Iso.symm_self_id_assoc]
    rw [← Iso.trans_assoc (LineBundle.dualIso (L.transport a b hab)),
      LineBundle.dualIso_comp, L.transport_trans a b c hab hbc hac]
  transport_precompose k a b h h' := by
    let Pa := (LineBundle.pullbackComp k a).app L.bundle
    let Pb := (LineBundle.pullbackComp k b).app L.bundle
    have ha := dualPullbackIso_comp_inv k a L.bundle
    have hb : LineBundle.dualIso Pb ≪≫ (LineBundle.dualPullbackIso (k ≫ b) L.bundle).symm =
        (LineBundle.dualPullbackIso k ((LineBundle.pullback b).obj L.bundle)).symm ≪≫
          (LineBundle.pullback k).mapIso (LineBundle.dualPullbackIso b L.bundle).symm ≪≫
            (LineBundle.pullbackComp k b).app L.bundle.dual := by
      simpa only [Pb, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc, LineBundle.dualIso_symm,
        Functor.mapIso_symm] using congrArg Iso.symm (dualPullbackIso_comp_inv k b L.bundle)
    unfold dualTransport
    rw [L.transport_precompose k a b h h']
    simp only [← LineBundle.dualIso_comp, Functor.mapIso_trans, Iso.trans_assoc]
    rw [← Iso.trans_assoc (LineBundle.dualPullbackIso (k ≫ a) L.bundle)
        (LineBundle.dualIso Pa.symm), ha, hb]
    simp only [Iso.trans_assoc]
    rw [← Iso.trans_assoc (LineBundle.dualPullbackIso k ((LineBundle.pullback a).obj L.bundle)),
      ← LineBundle.dualPullbackIso_naturality k (L.transport a b h)]
    simp only [Iso.trans_assoc, Iso.self_symm_id_assoc, Functor.mapIso_symm]

end EquivariantLineBundle

end Langlands.AlgebraicGeometry.Picard
