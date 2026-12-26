import Langlands.Endoscopy.MW.DualComparison

/-! # Functoriality of the pinned complex dual -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Nonstandard Ngo

namespace ComparesDual

variable {D E J : BasedDatum.{0,0,0}} {e : RootPairing.Equiv D.datum E.datum}
  {u : RootPairing.Equiv E.datum J.datum} {f g : DualIso D E}

theorem unique (hf : ComparesDual D E e f) (hg : ComparesDual D E e g) : f = g := by
  apply SplitPinning.Iso.ext_torus_index _ (hf.2.trans hg.2.symm)
  apply Iso.ext
  apply IsSplitTorus.hom_ext_of_characters (complexPin E).isSplitTorus
  intro χ
  obtain ⟨y, rfl⟩ := (charEquiv (X := E.Y) ℂ).surjective χ
  rw [charEquiv_apply]
  exact (hf.1 y).trans (hg.1 y).symm

theorem refl (D : BasedDatum.{0,0,0}) :
    ComparesDual D D (RootPairing.Equiv.id D.datum) (SplitPinning.Iso.refl _) :=
  ⟨fun _ => Category.id_comp _, rfl⟩

theorem trans {b : DualIso E J} (hf : ComparesDual D E e f) (hb : ComparesDual E J u b) :
    ComparesDual D J (u.comp e) (f.trans b) := by
  constructor
  · intro y
    change (f.torusIso.hom ≫ b.torusIso.hom) ≫ charOf ℂ y = _
    rw [Category.assoc, hb.1]
    exact hf.1 _
  · change f.indexEquiv.trans b.indexEquiv = _
    rw [hf.2, hb.2]
    rfl

private def swap (D E : BasedDatum.{0,0,0}) (e : RootPairing.Equiv D.datum E.datum) :
    RootPairing.Equiv (dualDatum E).datum (dualDatum D).datum where
  weightMap := e.coweightMap
  coweightMap := e.weightMap
  indexEquiv := e.indexEquiv.symm
  weight_coweight_transpose := by
    ext x y
    exact (e.toLinearMap_weightEquiv x y).symm
  root_weightMap := e.coroot_coweightMap
  coroot_coweightMap := e.root_weightMap
  bijective_weightMap := e.bijective_coweightMap
  bijective_coweightMap := e.bijective_weightMap

private theorem simple (D : BasedDatum.{0,0,0}) (a : D.I) :
    a ∈ (complexPin D).base.support ↔ a ∈ D.base.support :=
  (basedChevGroup ℂ (dualDatum D).datum (dualDatum D).base).splitPinning_simple_iff a

private theorem coord (D : BasedDatum.{0,0,0}) (x : D.Y) :
    (splitDatumEquiv (dualDatum D) ℂ).weightEquiv (charOf ℂ x) = x :=
  (basedChevGroup ℂ (dualDatum D).datum (dualDatum D).base).splitPinningEquiv_weightMap_charOf x

private theorem pullback (e : RootPairing.Equiv D.datum E.datum) (f : DualIso D E)
    (h : ∀ x : D.Y, f.torusIso.inv ≫ charOf ℂ x = charOf ℂ (e.coweightEquiv.symm x))
    (y : E.Y) : f.torusIso.hom ≫ charOf ℂ y = charOf ℂ (e.coweightMap y) := by
  apply (Iso.eq_inv_comp f.torusIso).mp
  exact (h (e.coweightMap y) |>.trans
    (congrArg (charOf ℂ) (e.coweightEquiv_symm_coweightMap y))).symm

theorem existsUnique (D E : BasedDatum.{0,0,0}) (e : RootPairing.Equiv D.datum E.datum)
    (he : ∀ a, a ∈ D.base.support ↔ e.indexEquiv a ∈ E.base.support) :
    ∃! f : DualIso D E, ComparesDual D E e f := by
  let d := splitDatumEquiv (dualDatum D) ℂ
  let b := splitDatumEquiv (dualDatum E) ℂ
  let v := b.symm.comp ((swap D E e).symm.comp d)
  have hv : ∀ a, a ∈ (complexPin D).base.support ↔ v.indexEquiv a ∈ (complexPin E).base.support :=
    fun a => (simple D a).trans ((he a).trans (simple E _).symm)
  let g := (complexPin D).isoOfRootDatumEquiv (complexPin E) v hv
  have hg : ComparesDual D E e g := by
    refine ⟨pullback e g ?_, ?_⟩
    · intro x
      have h := DFunLike.congr_fun
        ((complexPin D).isoOfRootDatumEquiv_character (complexPin E) v hv) (charOf ℂ x)
      change g.torusIso.inv ≫ charOf ℂ x =
        b.weightEquiv.symm (e.coweightEquiv.symm (d.weightEquiv (charOf ℂ x))) at h
      exact h.trans ((LinearEquiv.symm_apply_eq b.weightEquiv).mpr
        ((congrArg e.coweightEquiv.symm (coord D x)).trans (coord E _).symm))
    · exact (complexPin D).isoOfRootDatumEquiv_indexEquiv (complexPin E) v hv
  exact ⟨g, hg, fun _ h => h.unique hg⟩

private def outer (D : BasedDatum.{0,0,0}) (a : basedAutomorphisms D.datum D.base) : DualIso D D :=
  (complexPin D).isoOfBasedRootDatumAut
    (splitOuterEquiv (dualDatum D) ℂ (flipBased D.datum D.base a))

private theorem outer_spec (D : BasedDatum.{0,0,0}) (a : basedAutomorphisms D.datum D.base) :
    ComparesDual D D a.val (outer D a) := by
  refine ⟨pullback a.val _ ?_, ?_⟩
  · exact fun x => splitOuterTorus_char (dualDatum D) ℂ (flipBased D.datum D.base a) x
  · let b := splitOuterEquiv (dualDatum D) ℂ (flipBased D.datum D.base a)
    exact (complexPin D).isoOfRootDatumEquiv_indexEquiv (complexPin D) b.val b.property

theorem intertwine (hf : ComparesDual D E e f) (a : basedAutomorphisms D.datum D.base)
    (b : basedAutomorphisms E.datum E.base) (h : e.comp a.val = b.val.comp e) :
    (dualPinnedAction D a).asIso ≪≫ f.groupIso = f.groupIso ≪≫ (dualPinnedAction E b).asIso := by
  have hl := (outer_spec D a).trans hf
  rw [h] at hl
  exact congrArg SplitPinning.Iso.groupIso (hl.unique (hf.trans (outer_spec E b)))

private theorem torus (hf : ComparesDual D E e f) (κ : DualTorus D) :
    dualTorusSections D κ ≫ (CommGroupScheme.groupHom f.torusIso.hom).hom.hom =
      dualTorusSections E (κ.comp e.coweightMap.toAddMonoidHom.toMultiplicative) := by
  apply (torusPointsEquiv (X := E.Y) ℂ _).injective
  apply MonoidHom.ext
  intro y
  have h := congrArg (fun m => (CommGroupScheme.groupHom m).hom.hom) (hf.1 y.toAdd)
  change (CommGroupScheme.groupHom f.torusIso.hom).hom.hom ≫
    (CommGroupScheme.groupHom (charOf ℂ y.toAdd)).hom.hom = _ at h
  refine (gmPoints_charOf ℂ y.toAdd _ (dualTorusSections D κ ≫
    (CommGroupScheme.groupHom f.torusIso.hom).hom.hom)).symm.trans ?_
  erw [Category.assoc, h, gmPoints_charOf]
  simp only [dualTorusSections, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  rfl

theorem onTorus (hf : ComparesDual D E e f) (κ : DualTorus D) :
    dualSection D κ ≫ f.groupIso.hom.hom.hom =
      dualSection E (κ.comp e.coweightMap.toAddMonoidHom.toMultiplicative) := by
  have h := congrArg (fun m => m.hom.hom) f.square
  change (dualTorusInclusion D).hom.hom ≫ f.groupIso.hom.hom.hom =
    (CommGroupScheme.groupHom f.torusIso.hom).hom.hom ≫ (dualTorusInclusion E).hom.hom at h
  change (dualTorusSections D κ ≫ (dualTorusInclusion D).hom.hom) ≫ _ = _
  rw [Category.assoc, h]
  exact (Category.assoc (dualTorusSections D κ)
    (CommGroupScheme.groupHom f.torusIso.hom).hom.hom (dualTorusInclusion E).hom.hom).symm.trans
      (congrArg (fun t => t ≫ (dualTorusInclusion E).hom.hom) (hf.torus κ))

end ComparesDual

theorem dualComparison : DualComparisonStatement :=
  fun D E e => ⟨ComparesDual.existsUnique D E e, ComparesDual.refl D,
    fun _ hf => ⟨fun _ _ _ hg => hf.trans hg, hf.onTorus, hf.intertwine⟩⟩

end Langlands.Endoscopy.MW
