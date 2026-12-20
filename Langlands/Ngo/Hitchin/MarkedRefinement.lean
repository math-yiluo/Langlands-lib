import Langlands.Ngo.Hitchin.MarkedNorm

/-! # Shrinking a marked square to a chosen open neighbourhood -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u

namespace Langlands.Ngo.Hitchin.MarkedModification

variable {Z Y : Scheme.{u}} {z : Z ⟶ Y} {Q : ModificationSquare Y}
  (m : MarkedModification z Q) {D : Scheme.{u}} {l : D ⟶ Q.D.left}
  {d : Z ⟶ D} (hd : d ≫ l = m.d)

include hd in
theorem cartesian_restrict [Mono l] : IsPullback d (𝟙 Z) (l ≫ Q.D.hom) z := by
  have h : IsPullback d (𝟙 Z) l m.d := .of_vert_isIso_mono ⟨by rw [hd, Category.id_comp]⟩
  simpa only [Category.comp_id] using h.paste_vert m.cartesian

include hd in
theorem excision_restrict [IsClosedImmersion z] [Mono l] :
    IsIso (pullback.snd (l ≫ Q.D.hom)
      (Scheme.IdealSheafData.vanishingIdeal Q.U.hom.opensRange.compl).subschemeι) := by
  let I := Scheme.IdealSheafData.vanishingIdeal Q.U.hom.opensRange.compl
  have hle : z.ker ≤ I.subschemeι.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    apply Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp
    change (Set.range Q.U.hom)ᶜ ⊆ (z.ker.support : Set Y)
    rw [m.complement, compl_compl]
    exact z.range_subset_ker_support
  have hp := (IsPullback.of_id_snd (f := IsClosedImmersion.lift z I.subschemeι hle)).paste_horiz
    (m.cartesian_restrict hd)
  rw [IsClosedImmersion.lift_fac] at hp
  rw [← hp.isoPullback_inv_snd]
  infer_instance

include hd in
theorem equation_restrict [Mono l] (T : Scheme.{u}) (f : T ⟶ D) :
    f.appTop (l.appTop m.t) = 0 ↔ ∃ g : T ⟶ Z, g ≫ d = f := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, m.equation]
  simp only [← hd, ← Category.assoc, cancel_mono]

variable [IsClosedImmersion z] [IsOpenImmersion l]

/-- Replace the étale piece by an open subscheme containing the marked lift.
The open complement is fixed and the overlap is pulled back. -/
def shrink (hd : d ≫ l = m.d) : m.Refinement := by
  let a := pullback.fst Q.j.left l
  let b := pullback.snd Q.j.left l
  have hw : b ≫ l = a ≫ Q.j.left := pullback.condition.symm
  let A : ModificationSquare Y := {
    U := Q.U
    D := Over.mk (l ≫ Q.D.hom)
    K := Over.mk (a ≫ Q.K.hom)
    i := Over.homMk (a ≫ Q.i.left) (by
      change (a ≫ Q.i.left) ≫ Q.U.hom = a ≫ Q.K.hom
      rw [Category.assoc, Over.w])
    j := Over.homMk b (by
      change b ≫ l ≫ Q.D.hom = a ≫ Q.K.hom
      rw [← Category.assoc, hw, Category.assoc, Over.w])
    openPiece := Q.openPiece
    etalePiece := inferInstanceAs (Etale (l ≫ Q.D.hom))
    overlap := (IsPullback.of_hasPullback Q.j.left l).paste_horiz Q.overlap
    excision := m.excision_restrict hd }
  let m' : MarkedModification z A := {
    complement := m.complement
    d := d
    cartesian := m.cartesian_restrict hd
    t := l.appTop m.t
    equation := m.equation_restrict hd
    u := Units.map a.appTop.hom.toMonoidHom m.u
    unit_eq := by
      change a.appTop (m.u : Γ(Q.K.left, ⊤)) = b.appTop (l.appTop m.t)
      rw [m.unit_eq, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hw] }
  refine ⟨A, m', 𝟙 _, Over.homMk l rfl, Over.homMk a rfl, ?_, ?_, rfl⟩
  · rw [Category.comp_id]
    rfl
  · exact Over.OverMorphism.ext hw

/-- A map of the étale piece lifts locally through an open immersion once
its restriction along the mark lifts. -/
theorem lift_open {C S : Scheme.{u}} (g : C ⟶ S) [IsOpenImmersion g]
    (b : Q.D.left ⟶ S) (x : Z ⟶ C) (hx : x ≫ g = m.d ≫ b) :
    ∃ (U : m.Refinement) (f : U.square.D.left ⟶ C),
      f ≫ g = U.etaleMap.left ≫ b ∧ U.marked.d ≫ f = x ∧ U.marked.d ≫ U.etaleMap.left = m.d := by
  let d := pullback.lift m.d x hx.symm
  have hd : d ≫ pullback.fst b g = m.d := pullback.lift_fst _ _ _
  exact ⟨m.shrink hd, pullback.snd b g, pullback.condition.symm, pullback.lift_snd _ _ _, hd⟩

end Langlands.Ngo.Hitchin.MarkedModification
