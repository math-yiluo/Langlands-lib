import Langlands.Stabilization.Geometric.UnipotentLinearRows
import Langlands.Stabilization.Geometric.StableFlagSupport

/-! # Independent generating sets for the Weyl comparisons -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open CoefficientCase CoefficientCase.IdentityAuxiliaries CoefficientSystem.Resolved.StableBlock
open CoefficientCase.StableLevel.Sources.ProductData

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S V : Finset (Place F)}
    {q : FinitePlace F} {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}
    {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}

theorem CoefficientCase.StableLevel.ConstantTerms.same_absence
    {f g : A.T.space} (T : R.ConstantTerms f) (U : R.ConstantTerms g) (a : R.SourceIndex) :
    (T.indexFactor a).image = none ↔ (U.indexFactor a).image = none := by
  rcases a with a | ⟨i,a⟩ <;> rfl

theorem CoefficientCase.IdentityAuxiliaries.Matched.same_absence
    {f g : A.T.space} (T : H.Matched R K f) (U : H.Matched R K g) (a : H.FlagIndex R K) :
    (T.indexFactor a).image = none ↔ (U.indexFactor a).image = none := by
  rcases a with ⟨e,a⟩ | a
  · exact (T.aux e).same_absence (U.aux e) a.val
  · exact T.base.same_absence U.base a.val.val

omit [DecidableEq (Place F)] in
private theorem absent_factor (x : OriginalFactor F) (h : x.image = none) : x.Represents none := by
  rcases x with ⟨B,f,e⟩
  change e = none at h
  subst e
  exact .absent B f

namespace CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization.Pullbacks

variable {Y : R.LeviLists} {G : Y.Original} {C : G.Comparison q (H.FlagPosition R K)}
    {N : C.Normalization} {J : Fibres (C := C) L X}
    {ht : H.TestLaws R K} {hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs}
    (P : Pullbacks N J ht hs)

/-- Identify each product presentation once, on the zero test of its Levi. -/
structure Products where
  rows : ∀ z, (product N J z).Rows
  zero : ∀ z i, (rowPresentations (rows z)).data i = (P.prod z).data i

namespace Products

variable {P} (B : P.Products) (U : H.LinearTests R K)

abbrev tests (z : C.family.LeviPositions) (f : A.T.space) : (product N J z).Family (U.matched f).base :=
  applyRows (B.rows z) U.base f

theorem data (z : C.family.LeviPositions) (i : (product N J z).block.Index) (f : A.T.space) :
    ((B.tests U z f).atTest i).data = (P.prod z).data i :=
  (applyRows_data (B.rows z) U.base f i).trans (B.zero z i)

local notation "baseAt" => reference (C := C)
local notation "prodAt" => product N J

/-- Each comparison has its own generating set. Detection is needed only for
an invisible reference index with a nonvanishing stable flag contribution. -/
structure Generators : Prop where
  levi : ∀ (z : C.family.LeviPositions) (i : ↥(prodAt (baseAt z.1)).visible),
    ∃ s : Set A.T.space, Submodule.span ℂ s = ⊤ ∧ ∀ f ∈ s,
      (P.levi z).Null i.val ((B.tests U (baseAt z.1) f).atTest i.val)
        ((B.tests U z f).atTest ((P.levi z).change.matching.index i.val))
        (B.data U (baseAt z.1) i.val f) (B.data U z ((P.levi z).change.matching.index i.val) f)
  group : ∀ (z : C.family.GroupPositions) (i : (prodAt (baseAt z.1.1)).block.Index)
    (l : C.family.Label z.1.1), i ∈ (prodAt (baseAt z.1.1)).visible ∨
      H.indexStable R K (P.blocks.selection.flagAt z i l) ≠ 0 →
    ∃ s : Set A.T.space, Submodule.span ℂ s = ⊤ ∧ ∀ f ∈ s,
      (P.group z).Null i ((B.tests U (baseAt z.1.1) f).atTest i)
        (IdentityAuxiliaries.Sources.flagTest (U.matched f) ht hs (N.positions.group z)
          (J.atFlag N z) ((P.group z).change.matching.index i)) (B.data U (baseAt z.1.1) i f)
        (IdentityAuxiliaries.Sources.flagTest_data ht hs (U.matched f) (N.positions.group z)
          (J.atFlag N z) ((P.group z).change.matching.index i))
  detect : ∀ (z : C.family.GroupPositions) (i : (prodAt (baseAt z.1.1)).block.Index)
    (l : C.family.Label z.1.1), i ∉ (prodAt (baseAt z.1.1)).visible →
      H.indexStable R K (P.blocks.selection.flagAt z i l) ≠ 0 →
        i ∈ ((B.rows (baseAt z.1.1)).family 0).extra

variable {B U}

theorem Generators.levi_null (g : B.Generators U) (z : C.family.LeviPositions)
    (i : ↥(prodAt (baseAt z.1)).visible) (f : A.T.space) :
    (P.levi z).Null i.val ((B.tests U (baseAt z.1) f).atTest i.val)
      ((B.tests U z f).atTest ((P.levi z).change.matching.index i.val))
      (B.data U (baseAt z.1) i.val f) (B.data U z ((P.levi z).change.matching.index i.val) f) := by
  obtain ⟨s,h,e⟩ := g.levi z i
  exact (P.levi z).null_of_generators i.val _ _ (B.data U _ _) (B.data U _ _)
    (applyRows_linear (B.rows _) U.base _) (applyRows_linear (B.rows _) U.base _) s h e f

theorem Generators.group_null (g : B.Generators U) (z : C.family.GroupPositions)
    (i : (prodAt (baseAt z.1.1)).block.Index) (l : C.family.Label z.1.1)
    (hi : i ∈ (prodAt (baseAt z.1.1)).visible ∨ H.indexStable R K (P.blocks.selection.flagAt z i l) ≠ 0)
    (f : A.T.space) :
    (P.group z).Null i ((B.tests U (baseAt z.1.1) f).atTest i)
      (IdentityAuxiliaries.Sources.flagTest (U.matched f) ht hs (N.positions.group z)
        (J.atFlag N z) ((P.group z).change.matching.index i)) (B.data U (baseAt z.1.1) i f)
      (IdentityAuxiliaries.Sources.flagTest_data ht hs (U.matched f) (N.positions.group z)
        (J.atFlag N z) ((P.group z).change.matching.index i)) := by
  obtain ⟨s,h,e⟩ := g.group z i l hi
  exact (P.group z).null_of_generators i _ _ (B.data U _ _)
    (fun y => IdentityAuxiliaries.Sources.flagTest_data ht hs (U.matched y) _ _ _)
    (applyRows_linear (B.rows _) U.base _) (U.flag_linear ht hs _ _ _) s h e f

variable (hp : ∀ f a, L.base.position (L.base.parameters a) ∉ Set.range (Y.old G.level) →
    Nonempty (RamifiedIntegral q (R.indexRow a).value) ∨ ((U.matched f).base.indexFactor a).Represents none)
    (hf : ∀ f a, L.position (L.flagParameters a) ∉ Set.range N.positions.group →
      H.indexStable R K a = 0 ∨ ((U.matched f).indexFactor a).Represents none)

def Generators.allTests (g : B.Generators U) (f : A.T.space) : P.Tests (U.matched f) where
  prod z := B.tests U z f
  data z i := B.data U z i f
  levi z i := g.levi_null z i f
  group z i l h := g.group_null z i l h f
  detect z i l h e := by
    change i ∈ (applyRows (B.rows (baseAt z.1.1)) U.base f).extra
    rw [applyRows_extra]
    exact g.detect z i l h e
  offProduct := hp f
  offFlag := hf f

include hp hf in
theorem Generators.span (g : B.Generators U) : Submodule.span ℂ (P.blocks.familyTests q ht hs) = ⊤ :=
  Pullbacks.span (P := P) Submodule.span_univ
    (fun f _ => ⟨U.matched f,⟨g.allTests hp hf f⟩⟩)

theorem Generators.span_of_support (g : B.Generators U)
    (pr : ∀ a, L.base.position (L.base.parameters a) ∉ Set.range (Y.old G.level) →
      ((U.matched 0).base.indexFactor a).image ≠ none → Nonempty (RamifiedIntegral q (R.indexRow a).value))
    (fl : ∀ a, L.position (L.flagParameters a) ∉ Set.range N.positions.group →
      ((U.matched 0).indexFactor a).image ≠ none → H.indexStable R K a = 0) :
    Submodule.span ℂ (P.blocks.familyTests q ht hs) = ⊤ := by
  refine g.span ?_ ?_
  · intro f a h
    by_cases e : ((U.matched 0).base.indexFactor a).image = none
    · exact .inr (absent_factor _ (((U.matched 0).base.same_absence (U.matched f).base a).mp e))
    exact .inl (pr a h e)
  · intro f a h
    by_cases e : ((U.matched 0).indexFactor a).image = none
    · exact .inr (absent_factor _ (((U.matched 0).same_absence (U.matched f) a).mp e))
    exact .inl (fl a h e)

/-- At a single added place the omitted rows need arithmetic data only if
the original image occurs. For flags one may instead exclude support. -/
theorem Generators.span_of_arithmetic (g : B.Generators U)
    (D : X.RawFamilies) (hR : R.Members X) (hK : ∀ e, (K e).Members X)
    (hc : ConjugacyMeasureStatement.{0})
    (hS : S = insert (Sum.inr q) A.V) (hq : Sum.inr q ∉ A.V)
    (pr : ∀ x i (c : ProperClass (Y.data i).M S),
      L.base.position (L.base.parameters x) = ⟨i,some (Y.index i c)⟩ →
      ¬ (Y.data i).M.IsUnramifiedAt ((Y.data i).rep c).datum q →
      ((U.matched 0).base.indexFactor x).image ≠ none →
      ∃ (T : UnramifiedLeviSystem.{0,0,0}) (a : T.Pair) (m : T.Datum a)
        (Z : R.ArithmeticComparison x q T a m),
        (⟨Z.J.M,Setting.ClassesWith.mk Z.J.D Z.J.model.elliptic⟩ : Σ M : Setting F, M.Eell) =
          ⟨(Y.data i).M,c.val.toEell⟩)
    (fl : ∀ y, L.position (L.flagParameters y) ∉ Set.range N.positions.group →
      ((U.matched 0).indexFactor y).image ≠ none → H.NoFlagSupport R K y ∨
      ∃ (E : CoefficientCase.{0,0,0,0} F) (T : UnramifiedLeviSystem.{0,0,0})
        (a : T.Pair) (m : T.Datum a) (Z : ArithmeticRow A E q T a m)
        (W : T.Matching) (e : T.Ext a m) (l : Z.model.Y.endoClasses Z.places),
        H.ArithmeticFlag R K q W (Z.targetEntry e l) y ∧ ¬ Z.M.IsUnramifiedAt Z.D q) :
    Submodule.span ℂ (P.blocks.familyTests q ht hs) = ⊤ := by
  refine g.span_of_support ?_ ?_
  · intro x hx hi
    obtain ⟨i,c,he,hr⟩ := Y.omitted G.level hS hq L.base x hx
    obtain ⟨T,a,m,Z,hZ⟩ := pr x i c he hr hi
    rw [← ((Y.data i).rep c).class_eq] at hZ
    exact ⟨Z.omitted D hR hc (ProperClass.ramified_of_same_class hZ hr)⟩
  · intro y hy hi
    rcases fl y hy hi with h | ⟨E,T,a,m,Z,W,e,l,h,hr⟩
    · exact H.zero_of_noFlagSupport R K y h
    exact H.zero_of_ramified_flag R K Z W e l y (H.flagRow R K q W _ D hR hK hc y h) hr

end Products
end CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization.Pullbacks

end Langlands.Stabilization.Geometric
