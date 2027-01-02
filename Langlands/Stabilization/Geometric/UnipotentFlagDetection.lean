import Langlands.Stabilization.Geometric.UnipotentLiftVisibility
import Langlands.Stabilization.Geometric.UnipotentMixedFlags
import Langlands.Stabilization.Geometric.StableFlagTransfer

/-! # Detection of invisible product indices at arithmetic flags -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

namespace Langlands.Stabilization.Geometric

open CoefficientCase CoefficientCase.IdentityAuxiliaries CoefficientSystem.Resolved.StableBlock
open IdentityAuxiliaries.Sources

namespace CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization.ProductLevels.Changes

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {q : FinitePlace F} {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}
    {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}
    {Y : R.LeviLists} {G : Y.Original} {C : G.Comparison q (H.FlagPosition R K)}
    {N : C.Normalization} {J : Fibres (C := C) L X}
    {ht : H.TestLaws R K} {hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs}
    {D : ProductLevels N J} (Z : D.Changes ht hs)

local notation "baseAt" => reference (C := C)
local notation "prodAt" => product N J

variable (z : C.family.GroupPositions)
    (i : (product N J (reference (C := C) z.1.1)).block.Index)
    (l : C.family.Label z.1.1)

/-- A comparison at one flag. Only a target with ordinary support needs
an identification of the added source row with the model vector. -/
structure SupportedCoordinate where
  label : (C.row z.1.1).J.model.Y.endoClasses (C.row z.1.1).J.places
  extension : (C.row z.1.1).U.Ext (C.row z.1.1).a (C.row z.1.1).m
  comparison : Z.pullbacks.FlagComparison z i ((C.row z.1.1).J.targetEntry extension label)
  bounded : (C.row z.1.1).U.OrdinarySupport ((C.row z.1.1).J.targetEntry extension label) →
    ∃ e : (C.row z.1.1).J.model.Y.classes (C.row z.1.1).J.places ≃ R.boundedAt (C.relative z.1.1).base.1,
      (D.lift (baseAt z.1.1)).HasRow (prodAt (baseAt z.1.1)) i
        (((C.row z.1.1).J.model.Y.transferVector label).embDomain e.toEmbedding) ∧
      ((∃ P, (C.row z.1.1).J.MatchedExtensions label extension P) ∨
        Nonempty ((C.row z.1.1).J.MeasuredImage label (R.X.atLevi (C.relative z.1.1).base.1)))

variable {Z z i} (a : Z.SupportedCoordinate z i) (hk : ∀ e, (K e).Members X)
    (hS : S = insert (Sum.inr q) A.V)

include hk hS in
theorem SupportedCoordinate.flagRow : H.FlagRow R K q (C.row z.1.1).U.byProfile
    ((C.row z.1.1).J.targetEntry a.extension a.label) (Z.pullbacks.blocks.selection.flagAt z i l) := by
  apply H.flagRow R K q _ _ D.families D.members hk D.measure
  apply Z.pullbacks.blocks.arithmetic_selected ht hs hS z i l
  apply Z.pullbacks.flagTest_of_extra
  exact entry_of_coordinate ht hs D.families D.members hk D.measure _ _ _ _ a.comparison

include hk hS a in
theorem SupportedCoordinate.extra (hn : H.indexStable R K (Z.pullbacks.blocks.selection.flagAt z i l) ≠ 0) :
    i ∈ ((D.rows (baseAt z.1.1)).family 0).extra := by
  have hf := a.flagRow l hk hS
  obtain ⟨e,he,hm⟩ := a.bounded (H.support_of_flag R K (C.row z.1.1).J _ _ _ _ hf hn)
  have hv : (C.row z.1.1).J.model.Y.transferVector a.label ≠ 0 := by
    rcases hm with ⟨P,hP⟩ | hY
    · exact (C.row z.1.1).J.vector_ne_of_matched a.label a.extension hP hf hn
    · obtain ⟨d⟩ := (R.L.groupAt (C.relative z.1.1).base.1).nonempty_extended transferRows
      exact (C.row z.1.1).J.vector_ne_of_image a.label a.extension D.families (D.members.groupAt (C.relative z.1.1).base.1)
        D.measure (prodAt (baseAt z.1.1)).rows d (fun _ => hY) hf hn
  refine (D.lift (baseAt z.1.1)).extra _ _ _ i ?_ he
  intro hz
  apply hv
  ext k
  exact (Finsupp.embDomain_apply_self e.toEmbedding _ k).symm.trans
    (DFunLike.congr_fun hz (e k))

variable (Z)

/-- Only invisible labels whose original image occurs require a support
check. The flag may have no support, or carry an arithmetic coordinate. -/
def SupportChecks : Prop :=
  ∀ (z : C.family.GroupPositions) (i : (prodAt (baseAt z.1.1)).block.Index)
    (l : C.family.Label z.1.1), i ∉ (prodAt (baseAt z.1.1)).visible →
    ¬ (D.lift (baseAt z.1.1)).OriginalAbsent (prodAt (baseAt z.1.1)) i →
    H.NoFlagSupport R K (Z.pullbacks.blocks.selection.flagAt z i l) ∨
      Nonempty (Z.SupportedCoordinate z i)

variable {Z}

include hk hS in
theorem SupportChecks.detect (t : Z.SupportChecks) (hv : i ∉ (prodAt (baseAt z.1.1)).visible)
    (hn : H.indexStable R K (Z.pullbacks.blocks.selection.flagAt z i l) ≠ 0) : i ∈ ((D.rows (baseAt z.1.1)).family 0).extra := by
  by_cases ha : (D.lift (baseAt z.1.1)).OriginalAbsent (prodAt (baseAt z.1.1)) i
  · exact ((D.lift (baseAt z.1.1)).extra_iff_visible _ _ _ i).mpr (.inr ha)
  rcases t z i l hv ha with h | h
  · exact False.elim (hn (H.zero_of_noFlagSupport R K _ h))
  · obtain ⟨c⟩ := h
    exact c.extra l hk hS hn

include hk hS in
theorem SupportChecks.vanishing (t : Z.SupportChecks) (hv : i ∉ (prodAt (baseAt z.1.1)).visible)
    (ha : ¬ (D.lift (baseAt z.1.1)).OriginalAbsent (prodAt (baseAt z.1.1)) i) :
    H.indexStable R K (Z.pullbacks.blocks.selection.flagAt z i l) = 0 := by
  by_contra hn
  have he := t.detect l hk hS hv hn
  exact (((D.lift (baseAt z.1.1)).extra_iff_visible _ _ _ i).mp he).elim hv ha

include hk hS in
theorem SupportChecks.generators (t : Z.SupportChecks) {U : H.LinearTests R K}
    (stable : ∀ e, (U.aux e).Preserves) (d : Z.products.MixedDescents U) :
    Z.products.Generators U :=
  d.generators stable fun _ _ l => t.detect l hk hS

end CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization.ProductLevels.Changes
end Langlands.Stabilization.Geometric
