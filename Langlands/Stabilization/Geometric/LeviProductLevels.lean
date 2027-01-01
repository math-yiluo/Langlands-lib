import Langlands.Stabilization.Geometric.ProperProductRows
import Langlands.Stabilization.Geometric.ArithmeticReferenceTests

/-! # Selection of product rows from the original Levi lists -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

namespace Langlands.Stabilization.Geometric.CoefficientCase.StableLevel

open GeometricRange PlaceProjection Sources.ProductData
open GlobalCentralTorus.UnramifiedProduct.Indexed

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {R : StableLevel A p S} {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}

theorem Members.groupAt (h : R.Members X) : ∀ j, R.L.groupAt j ∈ X.cases :=
  WithTop.recTopCoe h.full h.sub

namespace Sources

/-- The distinguished position uses the stable tensor identity of the
Levi itself. A proper position uses the lifted auxiliary realization. -/
inductive ProductLift (L : R.Sources) : R.Position → Type 1
  | direct {j} (hs : (R.X.atLevi j).StableTensor) : ProductLift L ⟨j,none⟩
  | proper {j e} (D : (R.X.atLevi j).ProperLift ((R.X.atLevi j).C.proper.aux e)
      ((L.lowerAt j).C e)) : ProductLift L ⟨j,some e⟩

namespace ProductLift

variable {L : R.Sources} {z : R.Position} (T : L.ProductLift z) (P : L.ProductData X z)

def test (f : (R.L.groupAt z.1).T.space) (i : P.block.Index) :
    (P.block.label i).OriginalTest A.V := by
  cases T with
  | @direct j hs =>
    exact ((R.X.atLevi j).originalTest P.rows hs P.quasi P.identity i f).move (R.places_at j)
  | @proper j e D =>
    exact (D.originalTest P.identity i f).move (R.places_at j)

def HasRow (i : P.block.Index) (w : R.boundedAt z.1 →₀ ℂ) : Prop := by
  cases T with
  | @direct j hs =>
    let a := (R.X.atLevi j).present P.rows hs P.quasi P.identity i
    exact (R.X.atLevi j).I.transferRow a.added = w
  | proper D => exact D.HasRow P.identity i w

variable (m : (R.X.atLevi z.1).Measures)
    (hi : LinearIndependent ℂ (heckeOrbital (R.X.atLevi z.1).P m.inclusion))

def rows : P.Rows := by
  cases T with
  | direct hs => exact P.distinguishedRows hs
  | proper D => exact P.properRows D m hi

def pairs : (T.rows P m hi).PairData := by
  cases T with
  | direct hs => exact Enlargement.directPairData P.rows hs P.quasi P.identity m
  | proper D => exact P.properPairs D m hi

theorem atTest (r : R.Restriction) (f : A.T.space) (i : P.block.Index) :
    (applyRows (T.rows P m hi) r f).atTest i = T.test P (r.atLevi z.1 f) i := by
  cases T with
  | @direct j hs =>
    exact congrArg (fun x => ((R.X.atLevi j).originalTest P.rows hs P.quasi P.identity i x).move
      (R.places_at j)) (r.testAt f j)
  | proper D => exact P.proper_atTest D m hi r f i

theorem extra (i : P.block.Index) {w : R.boundedAt z.1 →₀ ℂ} (hw : w ≠ 0)
    (h : T.HasRow P i w) : i ∈ ((T.rows P m hi).family 0).extra := by
  cases T with
  | direct => exact Set.mem_univ _
  | proper D => exact D.extra P.rows m hi P.identity i hw h

theorem realizes {U : UnramifiedLeviSplitting.{0,0,0}} {V : Finset U.Place}
    {l : U.endoClasses V} (i : P.block.Index) (e : U.classes V ≃ R.boundedAt z.1)
    (h : T.HasRow P i ((U.transferVector l).embDomain e.toEmbedding)) :
    ((T.pairs P m hi).pairs i).RealizesRow e l := by
  cases T with
  | direct hs => exact Enlargement.direct_realizes P.rows hs P.quasi P.identity i m e h
  | proper D => exact D.realizes P.rows m hi P.identity i e h

end ProductLift
end Sources

namespace LeviLists.Original

variable {Y : R.LeviLists} (G : Y.Original)

/-- Only the classes defined outside the original places require lifts. -/
structure Levels (L : R.Sources) where
  measures : ∀ j, (R.X.atLevi j).Measures
  tensor : ∀ j, (R.L.groupAt j).G.toMultipleGroup.IsQuasiSplit → (R.X.atLevi j).StableTensor
  lift : ∀ j (c : ProperClass (Y.data j).M A.V),
    let e := Y.index j (ProperClass.enlarge G.level c)
    (R.X.atLevi j).ProperLift ((R.X.atLevi j).C.proper.aux e) ((L.lowerAt j).C e)

namespace Levels

variable {G} {L : R.Sources} (D : G.Levels L)

def old (x : Y.Old) : L.ProductLift (Y.old G.level x) := by
  rcases x with ⟨⟨j,_|c⟩,h⟩
  · exact .direct (D.tensor j (h rfl))
  · exact .proper (D.lift j c)

variable {H : A.IdentityAuxiliaries p} {K : ∀ e, StableLevel (H.aux e) (H.q e) S}
    {q : FinitePlace F} {C : G.Comparison q (H.FlagPosition R K)} (N : C.Normalization)

def atPosition (z : C.family.LeviPositions) : L.ProductLift (N.positions.levi z) := by
  have hz : N.positions.levi z ∈ Set.range C.actions.productIndex := ⟨z,rfl⟩
  rw [C.product_range] at hz
  exact hz.choose_spec ▸ D.old hz.choose

end Levels
end LeviLists.Original
end Langlands.Stabilization.Geometric.CoefficientCase.StableLevel
