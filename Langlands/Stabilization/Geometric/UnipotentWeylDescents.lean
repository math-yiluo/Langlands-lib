import Langlands.Stabilization.Geometric.UnipotentWeylGenerators
import Langlands.Stabilization.Geometric.UnipotentDescentGenerators

/-! # Weyl comparisons from normalized descents on the original places -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

namespace CoefficientSystem.Resolved.StableBlock.Common

open StableLeviLabel.OriginalTest

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    [DecidableEq (Place F)] {S : Finset (Place F)}
    {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}
    {U B : X.StableBlock S} {A : U.Presentations V} {E : B.Presentations V}
    (C : Common A E) (i : U.Index) (s : Y → (U.label i).OriginalTest V)
    (t : Y → (B.label (C.change.matching.index i)).OriginalTest V)
    (hs : ∀ y, (s y).data = A.data i) (ht : ∀ y, (t y).data = E.data (C.change.matching.index i))

def Descent : Prop :=
  (C.target.data (C.left.change.matching.index i)).D.ByDescent (C.difference i s t hs ht)

theorem generators_of_descent (ls : LinearFamily s) (lt : LinearFamily t)
    (h : C.Descent i s t hs ht) :
    ∃ u : Set Y, Submodule.span ℂ u = ⊤ ∧ ∀ y ∈ u, C.Null i (s y) (t y) (hs y) (ht y) :=
  ⟨Set.univ,Submodule.span_univ,fun y _ => C.null_of_descent i s t hs ht ls lt h y⟩

end CoefficientSystem.Resolved.StableBlock.Common

section Weyl
open CoefficientCase CoefficientCase.IdentityAuxiliaries CoefficientSystem.Resolved.StableBlock
open CoefficientCase.StableLevel.Sources.ProductData

variable [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {q : FinitePlace F} {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}
    {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}

namespace CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization.Pullbacks

variable {Y : R.LeviLists} {G : Y.Original} {C : G.Comparison q (H.FlagPosition R K)}
    {N : C.Normalization} {J : Fibres (C := C) L X}
    {ht : H.TestLaws R K} {hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs}
    (P : Pullbacks N J ht hs)

namespace Products

variable {P} (B : P.Products) (U : H.LinearTests R K)

local notation "baseAt" => reference (C := C)
local notation "prodAt" => product N J

/-- The two comparisons before evaluating any stable distributions. Each
regular class can have a different spanning family of input tensors. -/
structure Descents : Prop where
  levi : ∀ (z : C.family.LeviPositions) (i : ↥(prodAt (baseAt z.1)).visible),
    (P.levi z).Descent i.val (fun f => (B.tests U (baseAt z.1) f).atTest i.val)
      (fun f => (B.tests U z f).atTest ((P.levi z).change.matching.index i.val))
      (B.data U (baseAt z.1) i.val) (B.data U z ((P.levi z).change.matching.index i.val))
  group : ∀ (z : C.family.GroupPositions) (i : (prodAt (baseAt z.1.1)).block.Index)
    (l : C.family.Label z.1.1), i ∈ (prodAt (baseAt z.1.1)).visible ∨
      H.indexStable R K (P.blocks.selection.flagAt z i l) ≠ 0 →
    (P.group z).Descent i (fun f => (B.tests U (baseAt z.1.1) f).atTest i)
      (fun f => IdentityAuxiliaries.Sources.flagTest (U.matched f) ht hs (N.positions.group z)
        (J.atFlag N z) ((P.group z).change.matching.index i)) (B.data U (baseAt z.1.1) i)
      (fun f => IdentityAuxiliaries.Sources.flagTest_data ht hs (U.matched f) (N.positions.group z)
        (J.atFlag N z) ((P.group z).change.matching.index i))

variable {B U}

theorem Descents.generators (d : B.Descents U)
    (detect : ∀ (z : C.family.GroupPositions) (i : (prodAt (baseAt z.1.1)).block.Index)
    (l : C.family.Label z.1.1), i ∉ (prodAt (baseAt z.1.1)).visible →
      H.indexStable R K (P.blocks.selection.flagAt z i l) ≠ 0 →
        i ∈ ((B.rows (baseAt z.1.1)).family 0).extra) : B.Generators U where
  levi z i := (P.levi z).generators_of_descent i.val _ _ (B.data U _ _) (B.data U _ _)
    (applyRows_linear (B.rows _) U.base _) (applyRows_linear (B.rows _) U.base _) (d.levi z i)
  group z i l hi := (P.group z).generators_of_descent i _ _ (B.data U _ _)
    (fun y => IdentityAuxiliaries.Sources.flagTest_data ht hs (U.matched y) _ _ _)
    (applyRows_linear (B.rows _) U.base _) (U.flag_linear ht hs _ _ _) (d.group z i l hi)
  detect := detect

end Products
end CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization.Pullbacks
end Weyl
end Langlands.Stabilization.Geometric
