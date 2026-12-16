import Langlands.Ngo.Endoscopy.Centralizer
import Langlands.GroupScheme.Reductive.StarActionIndependenceProof
import Langlands.GroupScheme.SplitExistence.TorusAut
import Langlands.GroupScheme.Torus.CharacterIsomorphism

/-! # Pinned actions on the split and dual groups -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence.ChevalleyData
open Langlands.GroupScheme.StarActionIndependence

universe u

section Split

variable (D : BasedDatum.{u,u,u}) (k : Type u) [Field k]

private theorem simple_iff (i : D.I) :
    i ∈ (splitPinning D k).base.support ↔ i ∈ D.base.support :=
  (basedChevGroup k D.datum D.base).splitPinning_simple_iff i

/-- Realize the based automorphism group on the actual pinned root datum. -/
def splitOuterEquiv : basedAutomorphisms D.datum D.base ≃*
    (splitPinning D k).basedRootDatumAut where
  toFun a := ⟨conjAut (splitDatumEquiv D k).symm a.val, fun i =>
    (simple_iff D k i).trans ((a.property i).trans (simple_iff D k _).symm)⟩
  invFun a := ⟨conjAut (splitDatumEquiv D k) a.val, fun i =>
    (simple_iff D k i).symm.trans ((a.property i).trans (simple_iff D k _))⟩
  left_inv a := by
    apply Subtype.ext
    apply equiv_ext_of_weightMap
    intro x
    let e := splitDatumEquiv D k
    change e.weightEquiv (e.symm.weightEquiv (a.val.weightEquiv
      (e.symm.weightEquiv.symm (e.weightEquiv.symm x)))) = a.val.weightEquiv x
    rw [show e.symm.weightEquiv = e.weightEquiv.symm by ext; rfl,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  right_inv a := by
    apply Subtype.ext
    apply equiv_ext_of_weightMap
    intro χ
    let e := splitDatumEquiv D k
    change e.symm.weightEquiv (e.weightEquiv (a.val.weightEquiv
      (e.weightEquiv.symm (e.symm.weightEquiv.symm χ)))) = a.val.weightEquiv χ
    rw [show e.symm.weightEquiv = e.weightEquiv.symm by ext; rfl,
      LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  map_mul' a b := Subtype.ext (map_mul (conjAut (splitDatumEquiv D k).symm) a.val b.val)

/-- The actual pinned action attached to the input based datum. -/
def splitOuterAction : basedAutomorphisms D.datum D.base →* Aut (splitGroup D k) :=
  (splitPinning D k).basedRootDatumAutLift.comp (splitOuterEquiv D k).toMonoidHom

/-- Restriction of the pinned action to the pinned maximal torus. -/
def splitOuterTorus : basedAutomorphisms D.datum D.base →* Aut (Tk (X := D.X) k) :=
  (splitPinning D k).basedRootDatumAutTorusLift.comp (splitOuterEquiv D k).toMonoidHom

variable (a : basedAutomorphisms D.datum D.base)

theorem splitOuterTorus_char (x : D.X) :
    (splitOuterTorus D k a).asIso.inv ≫ charOf k x = charOf k (a.val.weightEquiv x) := by
  have h := (splitPinning D k).basedRootDatumAutTorusLift_character (splitOuterEquiv D k a)
  have he := DFunLike.congr_fun h (charOf k x)
  let e := splitDatumEquiv D k
  change (splitOuterTorus D k a).asIso.inv ≫ charOf k x =
    e.symm.weightEquiv (a.val.weightEquiv (e.symm.weightEquiv.symm (charOf k x))) at he
  have hx (y : D.X) : e.weightEquiv (charOf k y) = y :=
    (basedChevGroup k D.datum D.base).splitPinningEquiv_weightMap_charOf y
  rw [he, show e.symm.weightEquiv = e.weightEquiv.symm by ext; rfl,
    LinearEquiv.symm_symm, hx, LinearEquiv.symm_apply_eq, hx]

theorem splitOuterTorus_eq :
    (splitOuterTorus D k a).asIso = torusAut k a.val.weightEquiv.symm.toAddEquiv := by
  apply Iso.symm_bijective.injective
  apply Iso.ext
  apply IsSplitTorus.hom_ext_of_characters (splitPinning D k).isSplitTorus
  intro χ
  obtain ⟨x, rfl⟩ := (charEquiv (X := D.X) k).surjective χ
  rw [charEquiv_apply, Iso.symm_hom, Iso.symm_hom, splitOuterTorus_char, torusAut_inv_comp_charOf]
  rfl

theorem splitOuterAction_square :
    (splitPinning D k).inclusion ≫ (splitOuterAction D k a).asIso.hom =
      torusEnd k a.val.weightEquiv.symm.toAddMonoidHom ≫ (splitPinning D k).inclusion := by
  have h := (splitPinning D k).basedRootDatumAutLift_square (splitOuterEquiv D k a)
  change _ = CommGroupScheme.groupHom (splitOuterTorus D k a).asIso.hom ≫ _ at h
  rw [splitOuterTorus_eq, groupHom_torusAut_hom] at h
  exact h

end Split

/-- Postcomposition by automorphisms acts on sections. -/
def onSections {S : Scheme.{u}} (G : GroupScheme S) :
    Aut G →* MulAut (𝟙_ (Over S) ⟶ G.X) where
  toFun a :=
    { toFun := fun x => x ≫ a.asIso.hom.hom.hom
      invFun := fun x => x ≫ a.asIso.inv.hom.hom
      left_inv := by
        intro x
        simp only [Category.assoc]
        exact (congrArg (fun f : G ⟶ G => x ≫ f.hom.hom) a.asIso.hom_inv_id).trans
          (Category.comp_id _)
      right_inv := by
        intro x
        simp only [Category.assoc]
        exact (congrArg (fun f : G ⟶ G => x ≫ f.hom.hom) a.asIso.inv_hom_id).trans
          (Category.comp_id _)
      map_mul' := fun _ _ => MonObj.mul_comp _ _ _ }
  map_one' := by ext x; simp
  map_mul' := by intro a b; ext x; simp

variable (D : BasedDatum.{0,0,0})

/-- The pinned action on the complex dual, indexed by based automorphisms of `D`. -/
def dualPinnedAction : basedAutomorphisms D.datum D.base →* Aut (complexDual D) :=
  (splitOuterAction (dualDatum D) ℂ).comp (flipBased D.datum D.base).toMonoidHom

/-- The corresponding automorphisms of complex points. -/
def dualPointAction := (onSections (complexDual D)).comp (dualPinnedAction D)

theorem dualTorusSections_precomp (f : D.Y →+ D.Y) (κ : DualTorus D) :
    dualTorusSections D κ ≫ (torusEnd ℂ f).hom.hom =
      dualTorusSections D (κ.comp f.toMultiplicative) := by
  apply (torusPointsEquiv (X := D.Y) ℂ _).injective
  rw [torusPointsEquiv_torusEnd]
  simp only [dualTorusSections, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  rfl

theorem dualPointAction_section (a : basedAutomorphisms D.datum D.base) (κ : DualTorus D) :
    dualPointAction D a (dualSection D κ) = dualSection D (dualAction D a.val κ) := by
  let b := flipBased D.datum D.base a
  have h := splitOuterAction_square (dualDatum D) ℂ b
  change (dualTorusSections D κ ≫ (dualTorusInclusion D).hom.hom) ≫
    (splitOuterAction (dualDatum D) ℂ b).asIso.hom.hom.hom =
      dualTorusSections D (dualAction D a.val κ) ≫ (dualTorusInclusion D).hom.hom
  rw [Category.assoc]
  have h' := congrArg (fun f => f.hom.hom) h
  change (dualTorusInclusion D).hom.hom ≫ _ =
    (torusEnd ℂ b.val.weightEquiv.symm.toAddMonoidHom).hom.hom ≫
      (dualTorusInclusion D).hom.hom at h'
  have hb : b.val.weightEquiv = a.val.coweightEquiv.symm := by
    ext y
    exact flipAut_weight D.datum a.val y
  rw [hb, LinearEquiv.symm_symm] at h'
  rw [h', ← Category.assoc, dualTorusSections_precomp]
  rfl

end Langlands.Ngo
