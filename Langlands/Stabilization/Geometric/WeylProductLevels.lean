import Langlands.Stabilization.Geometric.LeviProductLevels

/-! # Linear product families over the normalized Weyl comparison -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

namespace Langlands.Stabilization.Geometric

open CoefficientCase CoefficientCase.IdentityAuxiliaries CoefficientSystem.Resolved.StableBlock
open CoefficientCase.StableLevel.Sources.ProductData
open GeometricRange PlaceProjection GlobalCentralTorus.UnramifiedProduct.Indexed

namespace CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {q : FinitePlace F} {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}
    {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}
    {Y : R.LeviLists} {G : Y.Original} {C : G.Comparison q (H.FlagPosition R K)}
    {N : C.Normalization} {J : Fibres (C := C) L X}

/-- The original levels and the orbital independence inputs in a fixed comparison. -/
structure ProductLevels (N : C.Normalization) (J : Fibres (C := C) L X) where
  levels : G.Levels L.base
  families : X.RawFamilies
  members : R.Members X
  measure : ConjugacyMeasureStatement.{0}

namespace ProductLevels

variable (D : ProductLevels N J) (z : C.family.LeviPositions)

abbrev lift := D.levels.atPosition N z

def rows : (product N J z).Rows :=
  let j := (N.positions.levi z).1
  let m := D.levels.measures j
  (D.lift z).rows (product N J z) m (m.independent D.families (D.members.groupAt j) D.measure)

def pairs : (D.rows z).PairData :=
  let j := (N.positions.levi z).1
  let m := D.levels.measures j
  (D.lift z).pairs (product N J z) m (m.independent D.families (D.members.groupAt j) D.measure)

abbrev prod := rowPresentations (D.rows z)

def generators (i : (product N J z).block.Index) :
    ((D.prod z).data i).PairFamily (R.X.atLevi (N.positions.levi z).1)
      ((product N J z).image i) (D.pairs z).Index :=
  ((D.pairs z).pairs i).move (((D.rows z).family 0).test i)
    (R.places_at (N.positions.levi z).1) rfl

theorem source (i : (product N J z).block.Index) :
    (D.generators z i).source = (D.pairs z).source :=
  (((D.pairs z).pairs i).move_source (((D.rows z).family 0).test i)
    (R.places_at (N.positions.levi z).1) rfl).trans ((D.pairs z).uniform i)

theorem realizes {U : UnramifiedLeviSplitting.{0,0,0}} {V : Finset U.Place}
    {l : U.endoClasses V} (i : (product N J z).block.Index)
    (e : U.classes V ≃ R.boundedAt (N.positions.levi z).1)
    (h : (D.lift z).HasRow (product N J z) i ((U.transferVector l).embDomain e.toEmbedding)) :
    (D.generators z i).RealizesRow e l :=
  StableLeviLabel.Presentation.PairFamily.move_realizes e (((D.rows z).family 0).test i)
    (R.places_at (N.positions.levi z).1) rfl ((D.pairs z).pairs i)
    ((D.lift z).realizes _ _ _ i e h)

variable (ht : H.TestLaws R K) (hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs)

/-- Changes of the presentations determined by the product and flag tests at zero. -/
structure Changes where
  levi : ∀ z, Common (D.prod (reference (C := C) z.1)) (D.prod z)
  group : ∀ z, Common (D.prod (reference (C := C) z.1.1)) (onFlag N J ht hs z)
  visible : ∀ z, (levi z).Visible (product N J (reference (C := C) z.1)).visible
    (product N J z).visible

namespace Changes

variable {D ht hs} (Z : D.Changes ht hs)

def pullbacks : Pullbacks N J ht hs where
  prod := D.prod
  levi := Z.levi
  group := Z.group
  visible := Z.visible

def products : Z.pullbacks.Products where
  rows := D.rows
  zero _ _ := rfl

theorem atTest (U : H.LinearTests R K) (f : A.T.space) (i : (product N J z).block.Index) :
    ((Z.products.tests U z f).atTest i) =
      (D.lift z).test (product N J z) (U.base.atLevi (N.positions.levi z).1 f) i :=
  (D.lift z).atTest _ _ _ U.base f i

theorem extra (U : H.LinearTests R K) (f : A.T.space) (i : (product N J z).block.Index)
    {w : R.boundedAt (N.positions.levi z).1 →₀ ℂ} (hw : w ≠ 0)
    (h : (D.lift z).HasRow (product N J z) i w) :
    i ∈ (Z.products.tests U z f).extra := by
  rw [Pullbacks.Products.tests, applyRows_extra]
  exact (D.lift z).extra _ _ _ i hw h

end Changes
end ProductLevels
end CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization
end Langlands.Stabilization.Geometric
