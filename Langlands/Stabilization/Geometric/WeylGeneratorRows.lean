import Langlands.Stabilization.Geometric.WeylProductLevels

/-! # Moving product rows by ordinary orbital comparisons on generators -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

namespace Langlands.Stabilization.Geometric

open CoefficientCase CoefficientCase.IdentityAuxiliaries CoefficientSystem.Resolved.StableBlock

namespace CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization.ProductLevels.Changes

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {q : FinitePlace F} {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}
    {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}
    {Y : R.LeviLists} {G : Y.Original} {C : G.Comparison q (H.FlagPosition R K)}
    {N : C.Normalization} {J : Fibres (C := C) L X}
    {ht : H.TestLaws R K} {hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs}
    {D : ProductLevels N J} (Z : D.Changes ht hs) (O : G.OrbitalAction) (b : G.Classes)

local notation "baseAt" => reference (C := C)
local notation "prodAt" => product N J

/-- A single reindexing of the source tests at a product position
works simultaneously for all visible stable labels. -/
def Reindex (w : (C.relative b).inner.levis.Orbit × (C.relative b).ambient.relative.Orbit) : Prop :=
  let z : C.family.LeviPositions := ⟨b,w⟩
  ∃ r : (D.pairs z).Index → (D.pairs (baseAt b)).Index,
    (∀ j k, (R.X.atLevi (C.relative b).base.1).P.orbital k
        ((D.pairs (baseAt b)).source (r j)) =
      (R.X.atLevi (N.positions.levi z).1).P.orbital (O.atPosition (C.relative b) w k)
        ((D.pairs z).source j)) ∧
    ∀ i ∈ (prodAt (baseAt b)).visible,
      (Z.levi z).CommonOrbitals i (D.generators (baseAt b) i)
        (D.generators z ((Z.levi z).change.matching.index i)) r

variable (i : ↥(product N J (reference (C := C) b)).visible)
    {x : (C.row b).J.model.Y.endoClasses (C.row b).J.places}
    (e : (C.row b).J.model.Y.classes (C.row b).J.places ≃ R.boundedAt (C.relative b).base.1)

def transferred (h : (D.generators (baseAt b) i.val).RealizesRow e x) :
    ((D.prod (baseAt b)).data i.val).ReferenceRow (R.X.atLevi (C.relative b).base.1) x :=
  ((D.generators (baseAt b) i.val).referenceRow e h).span

theorem productPairs (h : (D.generators (baseAt b) i.val).RealizesRow e x)
    (w : (C.relative b).inner.levis.Orbit × (C.relative b).ambient.relative.Orbit)
    (hw : Z.Reindex O b w) : Z.pullbacks.ProductPairs O b i.val (transferred b i e h) w := by
  let z : C.family.LeviPositions := ⟨b,w⟩
  let j := (Z.levi z).change.matching.index i.val
  obtain ⟨r,ho,hu⟩ := hw
  refine ⟨(D.generators z j).added,?_⟩
  apply (Z.levi z).moves_of_generators i.val
    ((D.generators (baseAt b) i.val).referenceRow e h) (D.generators z j)
    (O.atPosition (C.relative b) w)
  apply (Z.levi z).moves_of_orbitals i.val (D.generators (baseAt b) i.val) (D.generators z j)
    r _ e h _ (hu i.val i.property)
  rw [D.source,D.source]
  exact ho

/-- Arithmetic identifications at the base product, with the flag
coordinates at the representatives of the extension orbits. -/
structure Coordinate (T : (C.row b).list.Generators) where
  label : (C.row b).J.model.Y.endoClasses (C.row b).J.places
  classes : (C.row b).J.model.Y.classes (C.row b).J.places ≃ R.boundedAt (C.relative b).base.1
  row : (D.lift (baseAt b)).HasRow (prodAt (baseAt b)) i.val
    (((C.row b).J.model.Y.transferVector label).embDomain classes.toEmbedding)
  orbital : ∀ k, (C.row b).J.model.Y.weighted (C.row b).J.model.top (C.row b).J.places k =
    R.orbitalAt (C.relative b).base.1 (classes k)
  transport : T.Transport label
  flags : ∀ (g : (C.row b).ι.Classes) w, Z.pullbacks.FlagComparison ⟨⟨b,g⟩,w⟩ i.val
    ((C.row b).J.targetEntry ((C.row b).list.representative g) label)

variable {Z b i}

def Coordinate.toReference {T : (C.row b).list.Generators} (a : Z.Coordinate b i T)
    (hw : ∀ w, Z.Reindex O b w) : Z.pullbacks.Reference O b T i where
  x := a.label
  transport := a.transport
  row := transferred b i a.classes (D.realizes (baseAt b) i.val a.classes a.row)
  orbital := a.orbital
  products w := Z.productPairs O b i a.classes (D.realizes (baseAt b) i.val a.classes a.row) w (hw w)
  flags := a.flags

theorem references (h : N.RepresentativeWeights b) (T : (C.row b).list.Generators)
    (hw : ∀ w, Z.Reindex O b w) (hc : ∀ i, Nonempty (Z.Coordinate b i T)) :
    Z.pullbacks.References O b := by
  refine ⟨h,T,fun j => ?_⟩
  obtain ⟨a⟩ := hc j
  exact ⟨a.toReference O hw⟩

end CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization.ProductLevels.Changes
end Langlands.Stabilization.Geometric
