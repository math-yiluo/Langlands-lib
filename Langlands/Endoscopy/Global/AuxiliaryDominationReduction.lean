import Langlands.Endoscopy.Global.AuxiliaryDualModelsProof
import Langlands.Endoscopy.Global.AuxiliaryFamily
import Langlands.Endoscopy.Global.AuxiliaryFibreComparison
import Langlands.Endoscopy.Global.InducedTorusProductUnramified
import Langlands.Endoscopy.Global.ZExtensionUnramified
import Langlands.GroupScheme.ZExtensionQuasiSplit

/-! # Assembling the attached fibre product in a global K-family -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.Stabilization.Geometric
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter

set_option autoImplicit false

namespace Langlands.Endoscopy.Global.AuxiliaryDualFibre

open AuxiliaryFibreProduct Realization.QuasiSplitAuxiliary

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {D : S.Datum}
  {R : Realization D} {u : ZExtension R.group.G}
  {pair : GlobalTorusPairingFamily F S.W} {A B : R.QuasiSplitAuxiliary}
  {Q : Attached pair A} {U : Attached pair B}

set_option backward.isDefEq.respectTransparency false

/-- Realize the specified dual lift on a family whose designated extension is
the given z-extension. The kernel parameter is pulled back from the first lift. -/
theorem realize {M : S.WeilModel} (hn : M.Normalized pair)
    (E : R.AuxiliaryFamily) (he : E.z = u) (hq : IsQuasiSplit u.H)
    (X : Lift R u) (h : Refines X (liftOf Q) (liftOf U)) :
    ∃ (C : R.QuasiSplitAuxiliary) (P : Attached pair C),
      Nonempty (Attached.FibreComparison P Q U) ∧
      ∀ v : FinitePlace F, E.IsGoodAt v → X.Inertia v → C.IsUnramifiedAt v := by
  subst u
  obtain ⟨c, hc, hf⟩ := h.parameter
  obtain ⟨L, d, f, hcont, ho, hi, hd, p⟩ := X
  obtain ⟨⟨dm, heq⟩, loc⟩ := auxiliaryDualModels F E.H E.index hq L d
  subst d
  let χ : E.extension.globalKernel.Character :=
    ⟨pair E.z.Z c, hn.automorphic E.z.Z E.extension.globalKernel.induced.isTorus c hc⟩
  let C : R.QuasiSplitAuxiliary := {
    base := E.base
    baseIndex := E.extension.index E.index
    baseIso := E.baseIso
    H := E.H
    extension := E.extension
    index := E.index
    index_base := rfl
    simplyConnected := E.simplyConnected
    quasiSplit := hq
    galoisL := L
    dualModel := dm
    baseClosure := E.baseClosure
    closure := E.closure
    localDualModel := fun v => by
      rw [← E.closure v]
      exact (loc v).some
    embedding := (L.weilPullback S.projection.toMonoidHom).group.subtype.comp f
    continuous := continuous_subtype_val.comp hcont
    lies_over := ho
    mem := fun x => (f x).property
    injective := fun _ _ e => hi (Subtype.ext e)
    dual := hd
    kernelCharacter := χ }
  let P : Attached pair C := ⟨p, c, hf, fun _ => rfl⟩
  refine ⟨C, P, Refines.comparison (P := P) (Q := Q) (U := U) h, ?_⟩
  intro v hv hw
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hv
  exact ⟨h₁, h₂, h₃, h₄, hw⟩

/-- Unramifiedness of the source and kernel of the common extension at
every place where both old auxiliary data are unramified. -/
theorem fibre_unramified (unr : ZExtensionUnramifiedStatement)
    (prod : InducedTorusProductUnramifiedStatement) {v : FinitePlace F}
    (ha : A.IsUnramifiedAt v) (hb : B.IsUnramifiedAt v) :
    UnramifiedAt v (fibre (extensionOf A) (extensionOf B)).H ∧
    UnramifiedAt v (fibre (extensionOf A) (extensionOf B)).Z.toGrp := by
  have h₁ := (unr F _ (extensionOf A) v).mp
    (IsUnramifiedGroup.of_iso (A.localIso (.inr v)) ha.1)
  have h₂ := (unr F _ (extensionOf B) v).mp
    (IsUnramifiedGroup.of_iso (B.localIso (.inr v)) hb.1)
  have ht := prod F (extensionOf A).Z (extensionOf B).Z v
    (extensionOf A).isZExtension.induced (extensionOf B).isZExtension.induced h₁.2 h₂.2
  exact ⟨(unr F _ (fibre (extensionOf A) (extensionOf B)) v).mpr ⟨h₁.1, ht⟩, ht⟩

/-- An attached common refinement with a chosen comparison, unramified
pointwise at every finite place where both original data are unramified. -/
structure CommonRefinement (Q : Attached pair A) (U : Attached pair B) where
  aux : R.QuasiSplitAuxiliary
  attached : Attached pair aux
  comparison : Attached.FibreComparison attached Q U
  unramified : ∀ v : FinitePlace F, A.IsUnramifiedAt v → B.IsUnramifiedAt v →
    aux.IsUnramifiedAt v

/-- Construct the comparison using the first standard lift. -/
theorem exists_commonRefinement (dual : AuxiliaryDualFibreStatement)
    (family : Realization.AuxiliaryFamily.ExistenceStatement (F := F))
    (qs : ZExtensionQuasiSplitStatement.{0}) (unr : ZExtensionUnramifiedStatement)
    (prod : InducedTorusProductUnramifiedStatement)
    {M : S.WeilModel} (hn : M.Normalized pair) (Q : Attached pair A) (U : Attached pair B) :
    Nonempty (CommonRefinement Q U) := by
  let z := fibre (extensionOf A) (extensionOf B)
  have hq := qs F _ z R.quasiSplit
  obtain ⟨E, he, good⟩ := family S D R z hq
  obtain ⟨J⟩ := dual F S D R (extensionOf A) (extensionOf B)
    A.quasiSplit B.quasiSplit (liftOf Q) (liftOf U)
  obtain ⟨C, P, ⟨m⟩, hC⟩ := realize hn E he hq J.lift J.refines
  refine ⟨C, P, m, ?_⟩
  intro v ha hb
  obtain ⟨hg, ht⟩ := fibre_unramified unr prod ha hb
  exact hC v (good v hg ht) (J.inertia ha.2.2.2.2 hb.2.2.2.2)

/-- One common refinement works simultaneously for all exceptional sets. -/
theorem domination (dual : AuxiliaryDualFibreStatement)
    (family : Realization.AuxiliaryFamily.ExistenceStatement (F := F))
    (qs : ZExtensionQuasiSplitStatement.{0}) (unr : ZExtensionUnramifiedStatement)
    (prod : InducedTorusProductUnramifiedStatement) : Attached.DominationStatement (F := F) := by
  intro S M pair hn D R A B Q U
  obtain ⟨C⟩ := exists_commonRefinement dual family qs unr prod hn Q U
  exact ⟨C.aux, C.attached, ⟨C.comparison⟩, fun _ hA hB v hv =>
    C.unramified v (hA v hv) (hB v hv)⟩

end Langlands.Endoscopy.Global.AuxiliaryDualFibre
