import Langlands.Stabilization.Geometric.FullProductGenerators

/-! # Moving chosen generators to the full family of reference pairs -/
noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

namespace Langlands.Stabilization.Geometric

open CoefficientCase CoefficientCase.IdentityAuxiliaries CoefficientSystem.Resolved.StableBlock
open CoefficientCase.StableLevel.Sources.ProductData
open GeometricRange PlaceProjection GlobalCentralTorus.UnramifiedProduct.Indexed

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {S : Finset (Place F)}
    {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}

namespace CoefficientSystem.Resolved.StableBlock.Common

variable {B : CoefficientCase.{0,0,0,0} F} {Y : A.Enlargement S} {U : B.Enlargement S}
    {V : Finset (Place F)} {H K : X.StableBlock S} {E : H.Presentations V} {N : K.Presentations V}
    (C : Common E N) (i : H.Index)
    {c : Option Y.D.ΔE} {d : Option U.D.ΔE} {I J : Type}
    (T : (E.data i).PairFamily Y c J) (P : (N.data (C.change.matching.index i)).PairFamily U d I)
    (r : I → J)

/-- Compare the two test families on the common group by one conjugation
on each component, after projecting to their respective targets. -/
def ConjugateTests : Prop :=
  let a := C.target.data (C.left.change.matching.index i)
  ∃ (p : (C.left.tensor i).Projection) (s : (C.rightTensor i).Projection),
    Nonempty a.Y.Measures ∧ ∀ j, ∃ t : a.G.ComponentPoints (S \ V) j, ∀ u x,
      (T.target (r u)).val (p.q.projectPoint ⟨j,x⟩) =
        (P.target u).val (s.q.projectPoint ⟨j,t⁻¹ * x * t⟩)

theorem commonOrbitals_of_conjugate (ht : T.FiniteTargets) (hp : P.FiniteTargets)
    (h : C.ConjugateTests i T P r) : C.CommonOrbitals i T P r := by
  obtain ⟨p,s,⟨m⟩,he⟩ := h
  exact C.commonOrbitals_of_transport i T P r ht hp
    (C.targetTransport_of_conjugate i T P r p s m he)

end CoefficientSystem.Resolved.StableBlock.Common

namespace CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization.ProductLevels

variable {p : A.ζ.Part A.V} {q : FinitePlace F}
    {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}
    {Y : R.LeviLists} {G : Y.Original} {C : G.Comparison q (H.FlagPosition R K)}
    {N : C.Normalization} {J : Fibres (C := C) L X}
    (D : ProductLevels N J) (z : C.family.LeviPositions)

def fullPairs : (D.rows z).PairData :=
  let j := (N.positions.levi z).1
  let m := D.levels.measures j
  (D.lift z).fullPairs (product N J z) m (m.independent D.families (D.members.groupAt j) D.measure)

def fullGenerators (i : (product N J z).block.Index) :
    ((D.prod z).data i).PairFamily (R.X.atLevi (N.positions.levi z).1)
      ((product N J z).image i) (D.fullPairs z).Index :=
  ((D.fullPairs z).pairs i).move (((D.rows z).family 0).test i)
    (R.places_at (N.positions.levi z).1) rfl

theorem full_source (i : (product N J z).block.Index) :
    (D.fullGenerators z i).source = (D.fullPairs z).source :=
  (((D.fullPairs z).pairs i).move_source (((D.rows z).family 0).test i)
    (R.places_at (N.positions.levi z).1) rfl).trans ((D.fullPairs z).uniform i)

theorem full_finite : (D.fullPairs z).FiniteTests :=
  (D.lift z).full_finite (product N J z) _ _

theorem full_targets (i : (product N J z).block.Index) : (D.fullGenerators z i).FiniteTargets :=
  StableLeviLabel.Presentation.PairFamily.move_finite (((D.rows z).family 0).test i)
    (R.places_at (N.positions.levi z).1) rfl _ ((D.full_finite z).2 i)

theorem full_realizes {U : UnramifiedLeviSplitting.{0,0,0}} {V : Finset U.Place}
    {l : U.endoClasses V} (i : (product N J z).block.Index)
    (e : U.classes V ≃ R.boundedAt (N.positions.levi z).1)
    (h : (D.lift z).HasRow (product N J z) i ((U.transferVector l).embDomain e.toEmbedding)) :
    (D.fullGenerators z i).RealizesRow e l :=
  StableLeviLabel.Presentation.PairFamily.move_realizes e (((D.rows z).family 0).test i)
    (R.places_at (N.positions.levi z).1) rfl ((D.fullPairs z).pairs i)
    ((D.lift z).full_realizes _ _ _ i e h)

namespace Changes

variable {ht : H.TestLaws R K} {hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs}
    {D} (Z : D.Changes ht hs) (O : G.OrbitalAction) (b : G.Classes)

local notation "baseAt" => reference (C := C)
local notation "prodAt" => product N J

/-- At every new generator choose a matching pair over the reference
position. This choice is common to all visible indices. -/
def FullTransport (w : (C.relative b).inner.levis.Orbit × (C.relative b).ambient.relative.Orbit) : Prop :=
  let t : C.family.LeviPositions := ⟨b,w⟩
  ∃ r : (D.pairs t).Index → (D.fullPairs (baseAt b)).Index,
    (D.levels.measures (C.relative b).base.1).Matches
      (D.levels.measures (N.positions.levi t).1) (O.atPosition (C.relative b) w)
      (fun j => (D.fullPairs (baseAt b)).source (r j)) (D.pairs t).source ∧
    ∀ i ∈ (prodAt (baseAt b)).visible,
      (Z.levi t).ConjugateTests i (D.fullGenerators (baseAt b) i)
        (D.generators t ((Z.levi t).change.matching.index i)) r

variable (i : ↥(product N J (reference (C := C) b)).visible)
    {x : (C.row b).J.model.Y.endoClasses (C.row b).J.places}
    (e : (C.row b).J.model.Y.classes (C.row b).J.places ≃ R.boundedAt (C.relative b).base.1)

def fullRow (h : (D.fullGenerators (baseAt b) i.val).RealizesRow e x) :
    ((D.prod (baseAt b)).data i.val).ReferenceRow (R.X.atLevi (C.relative b).base.1) x :=
  ((D.fullGenerators (baseAt b) i.val).referenceRow e h).span

theorem full_productPairs (h : (D.fullGenerators (baseAt b) i.val).RealizesRow e x)
    (w : (C.relative b).inner.levis.Orbit × (C.relative b).ambient.relative.Orbit)
    (hw : Z.FullTransport O b w) : Z.pullbacks.ProductPairs O b i.val (fullRow b i e h) w := by
  let t : C.family.LeviPositions := ⟨b,w⟩
  let j := (Z.levi t).change.matching.index i.val
  obtain ⟨r,hm,hu⟩ := hw
  refine ⟨(D.generators t j).added,?_⟩
  apply (Z.levi t).moves_of_generators i.val
    ((D.fullGenerators (baseAt b) i.val).referenceRow e h) (D.generators t j)
    (O.atPosition (C.relative b) w)
  apply (Z.levi t).moves_of_orbitals i.val (D.fullGenerators (baseAt b) i.val) (D.generators t j)
    r _ e h
  · rw [D.full_source,D.source]
    intro u k
    exact Enlargement.Measures.orbital _ _ _ _ _ hm u k
      ((D.full_finite (baseAt b)).1 (r u)) ((D.finiteTests t).1 u)
  · exact (Z.levi t).commonOrbitals_of_conjugate i.val _ _ r
      (D.full_targets (baseAt b) i.val) (D.finiteTargets t j) (hu i.val i.property)

variable {Z b i}

def Coordinate.fullReference {T : (C.row b).list.Generators} (a : Z.Coordinate b i T)
    (hw : ∀ w, Z.FullTransport O b w) : Z.pullbacks.Reference O b T i where
  x := a.label
  transport := a.transport
  row := fullRow b i a.classes (D.full_realizes (baseAt b) i.val a.classes a.row)
  orbital := a.orbital
  products w := Z.full_productPairs O b i a.classes (D.full_realizes (baseAt b) i.val a.classes a.row)
    w (hw w)
  flags := a.flags

theorem references_of_full (h : N.RepresentativeWeights b) (T : (C.row b).list.Generators)
    (hw : ∀ w, Z.FullTransport O b w) (hc : ∀ i, Nonempty (Z.Coordinate b i T)) :
    Z.pullbacks.References O b := by
  refine ⟨h,T,fun j => ?_⟩
  obtain ⟨a⟩ := hc j
  exact ⟨a.fullReference O hw⟩

end Changes
end CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization.ProductLevels
end Langlands.Stabilization.Geometric
