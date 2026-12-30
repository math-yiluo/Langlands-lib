import Langlands.Stabilization.Geometric.GlobalPositionBlocks
import Langlands.Stabilization.Geometric.GlobalBlockPullbacks

/-! # Common test presentations on the normalized Weyl family -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

namespace Langlands.Stabilization.Geometric

open CoefficientCase CoefficientCase.IdentityAuxiliaries CoefficientSystem.Resolved.StableBlock

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S V : Finset (Place F)}
    {q : FinitePlace F} {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}
    {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}
    {f : A.T.space}

namespace CoefficientSystem.Resolved.StableBlock

variable {U B : X.StableBlock S} {P : U.Presentations V} {E : B.Presentations V}

def Presentations.ofTests (s : ∀ i, (U.label i).OriginalTest V) : U.Presentations V :=
  ⟨fun i => (s i).data,fun i => (s i).label⟩

def Common.Null (C : Common P E) (i : U.Index) (s : (U.label i).OriginalTest V)
    (t : (B.label (C.change.matching.index i)).OriginalTest V)
    (hs : s.data = P.data i) (ht : t.data = E.data (C.change.matching.index i)) : Prop :=
  (C.pullRight i t ht).old.test t.test - (C.pullLeft i s hs).old.test s.test ∈
    (C.target.data (C.left.change.matching.index i)).D.stablyNull

end CoefficientSystem.Resolved.StableBlock

theorem StableLeviLabel.OriginalTest.move_data {V' : Finset (Place F)} (e : V = V')
    {a : StableLeviLabel.{0,0,0,0} F S} (s t : a.OriginalTest V) (h : s.data = t.data) :
    (s.move e).data = (t.move e).data := by
  subst V'
  exact h

namespace CoefficientCase.IdentityAuxiliaries.Sources

variable (ht : H.TestLaws R K) (hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs)

/-- Choose the presentation using zero as original test. It is unchanged
when the matched family is evaluated on the actual test. -/
def presentations : ∀ (z : H.FlagPosition R K) (h : FlagData X z), (flagBlock z h).Presentations A.V
  | .inl ⟨e,j⟩, h => Presentations.ofTests fun i =>
      StableLeviLabel.OriginalTest.move ((K e).places_at j)
        (((K e).X.atLevi j).originalTest h.rows (StableLevel.tensor_at (ht.stable e) j)
          h.quasi ((K e).partAt_unipotent j) i 0)
  | .inr j, h => Presentations.ofTests fun i =>
      StableLeviLabel.OriginalTest.move (R.places_at j)
        ((R.X.atLevi j).originalTest h.1.rows (StableLevel.tensor_at (hs h.2) j)
          h.1.quasi (R.partAt_unipotent j) i 0)

theorem flagTest_data (T : H.Matched R K f) (z : H.FlagPosition R K) (h : FlagData X z)
    (i : (flagBlock z h).Index) :
    (flagTest T ht hs z h i).data = (presentations ht hs z h).data i := by
  rcases z with ⟨e,j⟩ | j
  · rw [flagTest,presentations]
    apply StableLeviLabel.OriginalTest.move_data
    rfl
  · rw [flagTest,presentations]
    apply StableLeviLabel.OriginalTest.move_data
    rfl

end CoefficientCase.IdentityAuxiliaries.Sources

namespace CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization

variable {Y : R.LeviLists} {G : Y.Original} {C : G.Comparison q (H.FlagPosition R K)}
    (N : C.Normalization) (J : Fibres (C := C) L X)
    (ht : H.TestLaws R K) (hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs)

abbrev product (z : C.family.LeviPositions) : L.base.ProductData X (N.positions.levi z) :=
  J.atProduct _ (N.allowed z)

abbrev reference (b : G.Classes) : C.family.LeviPositions := ⟨b,(C.family.productBase b).2⟩

abbrev onFlag (z : C.family.GroupPositions) :=
  IdentityAuxiliaries.Sources.presentations ht hs (N.positions.group z) (J.atFlag N z)

/-- Original and enlarged tests move to a common presentation for every
product and flag. Only products impose a visibility condition. -/
structure Pullbacks where
  prod : ∀ z, (product N J z).block.Presentations A.V
  levi : ∀ z, Common (prod (reference (C := C) z.1)) (prod z)
  group : ∀ z, Common (prod (reference (C := C) z.1.1)) (onFlag N J ht hs z)
  visible : ∀ z, (levi z).Visible (product N J (reference (C := C) z.1)).visible
    (product N J z).visible

namespace Pullbacks

variable {N J ht hs} (P : Pullbacks N J ht hs)

def blocks : N.positions.Blocks L X where
  one _ := inferInstanceAs (Subsingleton Unit)
  pos b := N.positions.basePosition b
  refData b := product N J (reference (C := C) b)
  product := product N J
  flag := J.atFlag N
  levi z := (P.levi z).change
  group z := (P.group z).change
  visibility z := (P.levi z).respects (P.visible z)

variable (T : H.Matched R K f)

/-- Use the original tests of the product family at its base as the reference.
The two differences are on the old test spaces of the common presentations. -/
structure Tests where
  prod : ∀ z, (product N J z).Family T.base
  data : ∀ z i, ((prod z).atTest i).data = (P.prod z).data i
  levi : ∀ (z : C.family.LeviPositions) (i : ↥(product N J (reference (C := C) z.1)).visible),
    (P.levi z).Null i.val ((prod (reference (C := C) z.1)).atTest i.val)
      ((prod z).atTest ((P.levi z).change.matching.index i.val))
      (data (reference (C := C) z.1) i.val) (data z ((P.levi z).change.matching.index i.val))
  group : ∀ (z : C.family.GroupPositions) (i : (product N J (reference (C := C) z.1.1)).block.Index)
    (l : C.family.Label z.1.1), i ∈ (product N J (reference (C := C) z.1.1)).visible ∨
      H.indexStable R K (P.blocks.selection.flagAt z i l) ≠ 0 →
    (P.group z).Null i ((prod (reference (C := C) z.1.1)).atTest i)
      (IdentityAuxiliaries.Sources.flagTest T ht hs (N.positions.group z) (J.atFlag N z)
        ((P.group z).change.matching.index i)) (data (reference (C := C) z.1.1) i)
      (IdentityAuxiliaries.Sources.flagTest_data ht hs T (N.positions.group z) (J.atFlag N z)
        ((P.group z).change.matching.index i))
  detect : ∀ (z : C.family.GroupPositions) (i : (product N J (reference (C := C) z.1.1)).block.Index)
    (l : C.family.Label z.1.1), i ∉ (product N J (reference (C := C) z.1.1)).visible →
      H.indexStable R K (P.blocks.selection.flagAt z i l) ≠ 0 →
        i ∈ (prod (reference (C := C) z.1.1)).extra
  offProduct : ∀ a, L.base.position (L.base.parameters a) ∉ Set.range (Y.old G.level) →
    Nonempty (RamifiedIntegral q (R.indexRow a).value) ∨ (T.base.indexFactor a).Represents none
  offFlag : ∀ a, L.position (L.flagParameters a) ∉ Set.range N.positions.group →
    H.indexStable R K a = 0 ∨ (T.indexFactor a).Represents none

variable {P T}

def Tests.families (Z : P.Tests T) : P.blocks.Families q ht hs T where
  ref b := Z.prod (reference (C := C) b)
  prod := Z.prod
  levi z i := (P.levi z).agree _ _ _ (Z.data _ _) (Z.data _ _) (Z.levi z i)
  group z i l h := (P.group z).agree _ _ _ (Z.data _ _)
    (IdentityAuxiliaries.Sources.flagTest_data ht hs T _ _ _) (Z.group z i l h)
  detect := Z.detect
  offProduct a h := Z.offProduct a (by rw [← C.product_range]; exact h)
  offFlag := Z.offFlag

theorem Tests.mem (Z : P.Tests T) : f ∈ P.blocks.familyTests q ht hs :=
  ⟨T,⟨Z.families⟩⟩

theorem span {s : Set A.T.space} (h : Submodule.span ℂ s = ⊤)
    (hs' : ∀ f ∈ s, ∃ T : H.Matched R K f, Nonempty (P.Tests T)) :
    Submodule.span ℂ (P.blocks.familyTests q ht hs) = ⊤ := by
  apply top_unique
  rw [← h]
  apply Submodule.span_mono
  intro f hf
  obtain ⟨T,⟨Z⟩⟩ := hs' f hf
  exact Z.mem

end Pullbacks
end CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization
end Langlands.Stabilization.Geometric
