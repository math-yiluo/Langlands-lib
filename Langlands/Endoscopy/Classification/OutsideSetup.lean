import Langlands.Endoscopy.Classification.OutsideModel
import Langlands.Endoscopy.Classification.OutsideBase
import Langlands.Endoscopy.Classification.OutsideSplitting
import Langlands.Endoscopy.Classification.OutsideAdmissible
import Langlands.Endoscopy.Classification.OutsideMatching

/-! # Ordinary Hecke data in the coordinates of a signed assembly -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 4000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Stabilization.Global
namespace Langlands.Endoscopy.Classification
open PacketTable PacketTable.SimpleLifts
universe u v w i g r o h d b p q z
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places}
    (P : FiniteData T) (R : T.Rows.{u,v,w,i,g,r,o,0,h}) (A : Assembly (T.withSigns R))
    (O : Late.OrdinaryOrigin.{d,b,p,q,z} P.base.F D.E x.G.degree)

namespace PacketTable.SimpleLifts.FiniteData

/-- Identifications for the global cuspidal labels and the finite local groups. -/
structure Chart where
  embed : Late.CuspidalEmbedding D.c O.A
  points : ∀ v : Option T.V, PlaceGroupPoints P.base.F O.X.G (.inr (P.base.joint v)) ≃ₜ*
    (A.globalization.jointGroup v).identity.toSubgroup
  second : ∀ v, SecondCountableTopology (A.globalization.jointGroup v).X
  right : ∀ v, (A.globalization.jointGroup v).haar.IsMulRightInvariant

namespace Chart
variable {P R A O} (C : P.Chart R A O)

/-- A single measure decomposition for the whole complementary test space. -/
structure Split where
  ready : O.Ready
  fixed : ∀ z, D.c z = z ↔ z ∈ Set.range (algebraMap P.base.F D.E)
  above : ∀ v : Option T.V, (show FinitePlace D.E from A.globalization.jointPlace v).asIdeal.LiesOver
    (P.base.joint v).asIdeal
  hi : Function.Injective P.base.joint
  disjoint : ∀ S : Finset (FinitePlace P.base.F),
    Disjoint (Set.range (P.base.additional S)) (Set.range (P.base.selected hi)) ↔
      ∀ v ∈ S, v ≠ P.base.u₀ ∧ v ∉ Set.range P.base.v
  away : Measure (finiteFactorComplement P.base.F O.X.G (P.base.selected hi))
  [haar : away.IsHaarMeasure]
  [sigma : SigmaFinite away]
  coord : OutsideCoordinates A.globalization.jointGroup
    (Measure.haar : Measure (AdelicGroupPoints P.base.F O.X.G)) away
  local_eq : ∀ t v, (coord.coord t).1 v =
    (C.points v (atPlace P.base.F O.X.G (.inr (P.base.joint v)) t)).val
  outside_eq : ∀ t, (coord.coord t).2 = dropFiniteFactors P.base.F O.X.G (P.base.selected hi) t
  outside_one : ∀ v y, (coord.coord (ofPlace P.base.F O.X.G (.inr (P.base.joint v)) y)).2 = 1
  admissible : ∀ s, ComplementaryTest O.X (P.base.selected hi) s →
    ∀ t, coord.tensor t s ∈ O.X.D.space

attribute [instance] Split.haar Split.sigma

namespace Split
variable {C} (Q : C.Split) (S : OutsideSpace Q.away)
    (hs : ∀ s : S.tests, ComplementaryTest O.X (P.base.selected Q.hi) s.val)

/-- Use the specified ordinary spectral model and the tensor coordinates of
this splitting. The initial root is arbitrary. -/
def setup (u₀ : S.roots) : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,0,0,0,0} where
  F := P.base.F
  alg := P.base.algebra
  fixed := Q.fixed
  place := P.base.joint
  injective := Q.hi
  above := Q.above
  X := O.X
  affine := O.affine
  finiteType := O.finiteType
  localPoints := C.points
  Y := finiteFactorComplement P.base.F O.X.G (P.base.selected Q.hi)
  tensor := Q.coord.adelic O.X (fun t v => by rw [Q.local_eq]; exact Subtype.property _) S u₀
    (Q.admissible _ (hs (S.cross u₀ u₀)))
  local_eq := Q.local_eq
  regular := fun v => by
    let := C.second v
    infer_instance
  right := C.right
  sigma := fun v => by
    let := C.second v
    infer_instance
  A := O.A
  Z := O.Z
  P := O.P
  embed := C.embed
  ranks := O.ranks
  below := O.below
  separates := Q.ready.separates
  injectiveClass := Q.ready.injective
  J := HeckeDiagram.AllClasses (O.diagram.site O.site).S
  system := O.principal.system
  transfer := O.transfer
  I := (O.D.C O.site).invariant
  levels := O.D.R O.site
  stable := O.principal.forms
  stabilizes := Q.ready.stabilizes
  V := O.model.M.A
  zeroDim := O.model.height
  κ := O.model.M.κ
  levi := O.model.H
  classes := O.model.M.classes
  ordinary := O.model.ordinary
  discrete := O.model.discrete
  norms := fun _ _ _ _ => rfl
  characters := O.model.discrete.characters_of_spherical O.model.spherical
  full := O.model.full
  dim := O.ordinary.dim
  smooth := O.ordinary.smooth
  counted := Q.ready.counted.some
  sources := fun S' h' => Q.ready.sources S' h' _

end Split
end Chart
end PacketTable.SimpleLifts.FiniteData

/-- Assemble the ordinary model and the arithmetic splitting, uniformly in
all complementary tests satisfying the Hecke conditions. -/
def OutsideSetupStatement : Prop :=
  OutsideModelStatement.{d,b,p,q,z} → OutsideBaseStatement.{u,v,w,i,g,r,o,h} →
  OutsideSplittingStatement.{g} → OutsideAdmissibleStatement.{g} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places}
    (P : FiniteData T) (R : T.Rows.{u,v,w,i,g,r,o,0,h}) (A : Assembly (T.withSigns R))
    (O : Late.OrdinaryOrigin.{d,b,p,q,z} P.base.F D.E x.G.degree) (C : P.Chart R A O),
    ∃ Q : C.Split, ∀ (S : OutsideSpace Q.away)
      (hs : ∀ s : S.tests, ComplementaryTest O.X (P.base.selected Q.hi) s.val)
      (u₀ : S.roots), (Q.setup S hs u₀).AdmissibleOutside S

end Langlands.Endoscopy.Classification
