import Langlands.Endoscopy.CoTempered.AubertInductionTransfer

/-! # Opposite induction with chosen models of the inducing duals -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open CategoryTheory

variable {C : Type*} [Category C] {L : Type*} [Category L]
  {D : C ⥤ C} {DL : L ⥤ L} {I J : L ⥤ C} (N : I ⋙ D ≅ DL ⋙ J)
  {Yt Zt Zc : C} {X Y τw τ : L}

/-- Read the dual of a model of `I X` as opposite induction of a chosen model of `DL X`. -/
def inducedDualModelIso (a : Yt ≅ I.obj X) (u : DL.obj X ≅ τw) :
    D.obj Yt ≅ J.obj τw :=
  D.mapIso a ≪≫ N.app X ≪≫ J.mapIso u

/-- An extension induced through the chosen identifications remains induced, with the
Levi map read through the two chosen identifications of the Levi duals. -/
theorem dualMap_inducedDualModelIso (a : Yt ≅ I.obj X) (b : Zt ≅ I.obj Y)
    (u : DL.obj X ≅ τw) (v : DL.obj Y ≅ τ) (E : Yt ⟶ Zt) (f : X ⟶ Y)
    (h : E ≫ b.hom = a.hom ≫ I.map f) :
    dualMap D (inducedDualModelIso N a u) (inducedDualModelIso N b v) E =
      J.map (dualMap DL u v f) := by
  have hn : D.map (I.map f) ≫ N.hom.app Y = N.hom.app X ≫ J.map (DL.map f) :=
    N.hom.naturality f
  have he : D.map E ≫ D.map b.hom = D.map a.hom ≫ D.map (I.map f) := by
    rw [← D.map_comp, h, D.map_comp]
  have hi : D.map a.inv ≫ D.map a.hom = 𝟙 _ := by
    rw [← D.map_comp, Iso.inv_hom_id, D.map_id]
  simp only [dualMap, inducedDualModelIso, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, Iso.app_hom, Iso.app_inv, Category.assoc, reassoc_of% he,
    reassoc_of% hn, reassoc_of% hi, Iso.inv_hom_id_app_assoc, Functor.map_comp]

/-- For a preassigned target identification `ιZ`, this is the comparison `μ` from the
target model to the opposite induction in `AubertPiece`. -/
def inducedDualTargetIso (ιZ : D.obj Zt ≅ Zc) (b : Zt ≅ I.obj Y) (v : DL.obj Y ≅ τ) :
    Zc ≅ J.obj τ :=
  ιZ.symm ≪≫ inducedDualModelIso N b v

/-- The `dualE` equation with a fixed target identification and the resulting `μ`. -/
theorem dualMap_inducedDualTargetIso (ιZ : D.obj Zt ≅ Zc)
    (a : Yt ≅ I.obj X) (b : Zt ≅ I.obj Y) (u : DL.obj X ≅ τw) (v : DL.obj Y ≅ τ)
    (E : Yt ⟶ Zt) (f : X ⟶ Y) (h : E ≫ b.hom = a.hom ≫ I.map f) :
    dualMap D (inducedDualModelIso N a u) (ιZ ≪≫ inducedDualTargetIso N ιZ b v) E =
      J.map (dualMap DL u v f) := by
  simpa [inducedDualTargetIso] using dualMap_inducedDualModelIso N a b u v E f h

end Langlands.Endoscopy.CoTempered
