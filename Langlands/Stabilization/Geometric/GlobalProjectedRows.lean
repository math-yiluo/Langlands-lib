import Langlands.Stabilization.Geometric.AddedCoordinateTests

/-! # Local comparisons on the Weyl blocks of a singleton enlargement -/

noncomputable section
open Filter Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

namespace Langlands.Stabilization.Geometric

open Coefficient CoefficientCase CoefficientCase.IdentityAuxiliaries

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {q : FinitePlace F} {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}

namespace CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization.Pullbacks

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}
    {Y : R.LeviLists} {G : Y.Original} {C : G.Comparison q (H.FlagPosition R K)}
    {N : C.Normalization} {J : Fibres (C := C) L X}
    {ht : H.TestLaws R K} {hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs}
    (P : Pullbacks N J ht hs)

open IdentityAuxiliaries.Sources

/-- Check a flag on the projected coordinate at the transported label. -/
def FlagTest (z : C.family.GroupPositions)
    (l : (product N J (reference (C := C) z.1.1)).block.Index)
    (a : (C.row z.1.1).U.StableEntry) : Prop :=
  ProjectedFlag ht hs q a (N.positions.group z) (J.atFlag N z) ((P.group z).change.matching.index l)

theorem flagTest_of_extra (z : C.family.GroupPositions)
    (l : (product N J (reference (C := C) z.1.1)).block.Index)
    (a : (C.row z.1.1).U.StableEntry)
    (h : ∃ k, Nonempty ((P.group z).ExtraTests l k) ∧
      FlagEntry ht hs q a (N.positions.group z) (J.atFlag N z) ((P.group z).change.matching.index l) k) :
    P.FlagTest z l a := by
  obtain ⟨k,⟨t⟩,hk⟩ := h
  rw [t.identify] at hk
  exact (flagEntry_added ht hs q a _ _ _).mp hk

/-- A single model element for the whole product orbit and the selected
flags above one visible label. The label in the Weyl family is a singleton. -/
def LocalRow (b : G.Classes) (l : ↥(product N J (reference (C := C) b)).visible)
    (x : (C.row b).J.model.Y.endoClasses (C.row b).J.places) : Prop :=
  (C.row b).list.Profiles x ∧
  (∀ w, let z : C.family.LeviPositions := ⟨b,w⟩
        (product N J z).Measured (C.row b).J.model.top x ((P.levi z).change.matching.index l.val)) ∧
  ∀ (g : (C.row b).ι.Classes) w, P.FlagTest ⟨⟨b,g⟩,w⟩ l.val
    ((C.row b).J.targetEntry ((C.row b).list.lookup.symm ((C.row b).ι.selected g)) x)

def LocalRows (b : G.Classes) : Prop :=
  (∀ e, (C.row b).U.coeff (C.row b).a (C.row b).m e =
    (iLevi ((C.row b).list.datum e).datum (C.row b).J.D.datum : ℂ)) ∧
  ∀ l, ∃ x, P.LocalRow b l x

variable {P}

theorem LocalRows.measurements {b : G.Classes} (h : P.LocalRows b)
    (hS : S = insert (Sum.inr q) A.V) : Nonempty (Measurements P.blocks b) := by
  choose x hx using h.2
  have hm (l : ↥(product N J (reference (C := C) b)).visible) (w : C.family.Product b) :=
    P.blocks.measures_product b l w ((hx l).2.1 w.2)
  refine ⟨⟨x,fun l w => (hm l w).choose,fun l w => (hm l w).choose_spec.1,
    fun l w => (hm l w).choose_spec.2,h.1,fun l => (hx l).1,?_⟩⟩
  intro g l i
  exact P.blocks.arithmetic_selected ht hs hS ⟨⟨b,g⟩,i.2⟩ l.val i.1 ((hx l).2.2 g i.2)

end CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization.Pullbacks

namespace CoefficientSystem.Resolved.RawFamilies.IdentityFamily

open CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization

variable {hl : UnipotentRawLiftsStatement.{0,0,0,0,0}}
    {hr : UnipotentRestrictionStatement.{0,0,0,0,0,0}}
    {P : X.RawFamilies} {hf : UnipotentFactorizationStatement.{0,0,0,0,0}}
    (D : P.IdentityFamily hl hf hr S) (hi : UnipotentInductionStatement.{0,0,0,0})
    (hm : ∀ {B}, B ∈ X.cases → B.C.proper.Matches)

/-- Common pullbacks for spanning original tests and the local arithmetic
comparisons. Both use the same blocks at each good place. -/
def ProjectedTests : Prop :=
  ∀ {B a} (c : X.AtIdentity S B a), ∀ᶠ v in cofinite, ∀ (h : D.Ready c v)
    (k : ∀ e, D.Ready (D.down hi c e) v),
    let R := D.level hi c v h
    let K := fun e => D.level hi (D.down hi c e) v (k e)
    ∃ (Y : R.LeviLists) (G : Y.Original) (C : G.Comparison v ((D.aux hi c).FlagPosition R K))
      (N : C.Normalization) (J : Fibres (C := C) (D.sources hi c v h k) X)
      (Z : Pullbacks N J (D.testLaws hi c v h k transferRows (hm c.member))
        (D.stability hi c v h transferRows)) (s : Set B.T.space),
      Submodule.span ℂ s = ⊤ ∧ (∀ f ∈ s, ∃ T : (D.aux hi c).Matched R K f, Nonempty (Z.Tests T)) ∧
      ∀ b, Z.LocalRows b

theorem weyl_of_projected (ht : D.ProjectedTests hi hm) : D.WeylTests hi hm := by
  intro B a c
  filter_upwards [ht c] with v hv
  intro h k
  obtain ⟨Y,G,C,N,J,Z,s,hs,hf,hz⟩ := hv h k
  exact ⟨Y,G,C,N,Z.blocks,Pullbacks.span hs hf,fun b =>
    (hz b).measurements (congrArg (insert (Sum.inr v)) c.places.symm)⟩

end CoefficientSystem.Resolved.RawFamilies.IdentityFamily
end Langlands.Stabilization.Geometric
