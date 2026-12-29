import Langlands.Stabilization.Geometric.UnipotentPositionTests
import Langlands.Stabilization.Geometric.UnipotentColumnTransfers

/-! # Restriction columns from original tests on stable Levi families -/

noncomputable section
open Filter Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open CoefficientCase CoefficientCase.IdentityAuxiliaries

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {S : Finset (Place F)} {p : A.ζ.Part A.V}
    {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}

namespace CoefficientCase.IdentityAuxiliaries.OrbitPositions.Blocks

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}
    {D : H.OrbitPositions R K} (B : D.Blocks L X) (q : FinitePlace F)
    (ht : H.TestLaws R K) (hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs)
    {f : A.T.space} (T : H.Matched R K f)

/-- Compare the original tests at each occurrence to the reference
family. Only a contributing flag can require a missing reference label. -/
structure Families where
  ref : ∀ b, (B.refData b).Family T.base
  prod : ∀ z, (B.product z).Family T.base
  levi : ∀ (z : D.E.LeviPositions) (i : ↥(B.refData z.1).visible),
    ((prod z).atTest ((B.levi z).matching.index i.val)).Agree ((ref z.1).atTest i.val)
  group : ∀ (z : D.E.GroupPositions) (i : (B.refData z.1.1).block.Index) (l : D.E.Label z.1.1),
    i ∈ (B.refData z.1.1).visible ∨ H.indexStable R K (B.selection.flagAt z i l) ≠ 0 →
    (Sources.flagTest T ht hs (D.group z) (B.flag z) ((B.group z).matching.index i)).Agree
      ((ref z.1.1).atTest i)
  detect : ∀ (z : D.E.GroupPositions) (i : (B.refData z.1.1).block.Index) (l : D.E.Label z.1.1),
    i ∉ (B.refData z.1.1).visible → H.indexStable R K (B.selection.flagAt z i l) ≠ 0 →
      i ∈ (ref z.1.1).extra
  offProduct : ∀ a, L.base.position (L.base.parameters a) ∉ Set.range D.levi →
    Nonempty (RamifiedIntegral q (R.indexRow a).value) ∨ (T.base.indexFactor a).Represents none
  offFlag : ∀ a, L.position (L.flagParameters a) ∉ Set.range D.group →
    H.indexStable R K a = 0 ∨ (T.indexFactor a).Represents none

def familyTests : Set A.T.space := {f | ∃ T : H.Matched R K f, Nonempty (B.Families q ht hs T)}

variable {B q ht hs T}

theorem Families.projected (U : B.Families q ht hs T) : B.Projected q T where
  product z i := (U.levi z i).compared
    ((U.prod z).represents_factor _ (.inl ((B.visibility z _).mp i.property)))
    ((U.ref z.1).represents_factor _ (.inl i.property))
  flag z i l h := by
    apply (U.group z i l h).compared (Sources.flag_represents T ht hs _ (B.flag z) _)
    apply (U.ref z.1.1).represents_factor
    exact or_iff_not_imp_left.mpr fun hi => U.detect z i l hi (h.resolve_left hi)
  offProduct := U.offProduct
  offFlag := U.offFlag

theorem familyTests_subset : B.familyTests q ht hs ⊆ B.projectedTests q := by
  rintro f ⟨T,⟨U⟩⟩
  exact ⟨T,⟨U.projected⟩⟩

theorem columns_of_families (hp : A.ζ.IsUnipotentPart A.V p)
    (span : Submodule.span ℂ (B.familyTests q ht hs) = ⊤) : B.selection.geometry.Columns q := by
  apply projected_columns (B := B) hp ht
  apply top_unique
  rw [← span]
  exact Submodule.span_mono familyTests_subset

end CoefficientCase.IdentityAuxiliaries.OrbitPositions.Blocks

namespace CoefficientSystem.Resolved.RawFamilies.IdentityFamily

variable {P : X.RawFamilies} {hl : UnipotentRawLiftsStatement.{0,0,0,0,0}}
    {hf : UnipotentFactorizationStatement.{0,0,0,0,0}}
    {hr : UnipotentRestrictionStatement.{0,0,0,0,0,0}}
    (D : P.IdentityFamily hl hf hr S) (hi : UnipotentInductionStatement.{0,0,0,0})
    (ht : TransferRowsStatement.{0}) (hm : ∀ {B a}, X.AtIdentity S B a → B.C.proper.Matches)

/-- The comparison may use any realization of the extension classes
on the selected positions, at a cofinite set depending on the case. -/
theorem classes_of_families
    (h : ∀ {B a} (c : X.AtIdentity S B a), ∀ᶠ v in cofinite, ∀ (hc : D.Ready c v)
      (kc : ∀ e, D.Ready (D.down hi c e) v),
      ∃ (O : (D.aux hi c).OrbitPositions (D.level hi c v hc)
          (fun e => D.level hi (D.down hi c e) v (kc e)))
        (W : O.Blocks (D.sources hi c v hc kc) X),
        Submodule.span ℂ (W.familyTests v (D.testLaws hi c v hc kc ht (hm c))
          (D.stability hi c v hc ht)) = ⊤ ∧
        ∀ b, Nonempty (W.selection.geometry.ExtensionClasses v b)) : D.HasClasses hi := by
  intro B a c
  filter_upwards [h c] with v hv
  intro hc kc
  obtain ⟨O,W,hspan,hclass⟩ := hv hc kc
  exact ⟨W.selection.geometry,OrbitPositions.Blocks.columns_of_families c.identity hspan,hclass⟩

end CoefficientSystem.Resolved.RawFamilies.IdentityFamily
end Langlands.Stabilization.Geometric
