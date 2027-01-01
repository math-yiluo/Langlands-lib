import Langlands.Endoscopy.Classification.LocalAubertPrincipalChart
import Langlands.Endoscopy.Classification.AubertMeasuredRows
import Langlands.Endoscopy.Classification.OrderedOrbitalProof

/-! A reference chart from the ordered datum and the installed principal entries. -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Orbital
open Langlands.GroupScheme HarmonicAnalysis Packet PrincipalCuts SimultaneousTransfer
open Transfers.OrderedCuts LocalGroup.OrderedOrbits _root_.CategoryTheory
open scoped Classical PointInstances CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1600000
universe u v w i g r o a t d
variable {k : Type t} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]

namespace Datum

private theorem cast_row {P P' Q Q' : Tests.{t,t}} {M : Matching P Q} {M' : Matching P' Q'}
    (ep : P = P') (eq : Q = Q') (h : HEq M M') (j : M'.regular) :
    ∃ i : M.regular, ∀ f, M.row i f = M'.row j (testCast ep f) := by
  subst P' Q'
  cases eq_of_heq h
  exact ⟨j,fun _ => rfl⟩

theorem AtCoordinate.row {m : Datum k} {A : TransferCoordinate.{t,t,d}}
    (c : m.AtCoordinate A) (j : m.N.rows m.E) :
    ∃ i : (A.m A.e).regular, ∀ f, (A.m A.e).row i f =
      (m.A.matching m.X.d m.conv m.reps).row j (testCast c.source f) :=
  cast_row c.source c.target c.same j

end Datum

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {s : A (B.P x).I}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (C : Charts k D (D.choice x s))

namespace Charts

/-- The two factor coordinates and the ambient coordinate are taken from
the same atlas. The class weights convert both raw sums to normalized ones. -/
structure ReferenceData where
  O : LocalGroup.OrderedOrbits (B.group x) (B.group (D.choice x s).pos.key)
    (B.group (D.choice x s).neg.key)
  central : C.ord.m.S.CentralMeasures
  tori : C.ord.m.S.TorusMeasures
  classes : O.Classes (C.ord.m.localMatching central tori)
  source : classes.SourceOrbits (fun z => (C.ord.point z).val * C.ord.rep)
  product : classes.ProductTarget (Atlas.productPoints D x s C.ord)
  scale : ∀ j, (classes.scale j : ℂ) =
    sqrtDiscriminant (Iso.refl C.ord.m.H) (C.ord.m.E.project j.val.val)
  ambient : TransferCoordinate.{t,t,d}
  coord : C.ord.m.AtCoordinate ambient
  left : TransferCoordinate.{t,t,d}
  right : TransferCoordinate.{t,t,d}
  pos : C.atlas.FactorEntry (D.choice x s).pos O.pos left
  neg : C.atlas.FactorEntry (D.choice x s).neg O.neg right

namespace ReferenceData
variable {C} (R : C.ReferenceData.{u,v,w,i,g,r,o,a,t,d}) [CharZero k]

theorem paired (f : B.S.Test (B.P x).group) (h : (C.atlas.table.E x s).Tests) :
    (∀ j, (B.group x).orbital (R.O.source (R.classes.row j)) f =
      (C.ord.m.A.matching C.ord.m.X.d C.ord.m.conv C.ord.m.reps).row j (C.ord.source f)) ∧
    ((C.atlas.table.E x s).Matches f h ↔
      R.O.Matches f (pair (D := C.atlas.table) (x := x) (s := s) h)) := by
  have src := R.classes.sourceTest_of_orbits R.source C.ord.m.trivial (C.ord.source_apply f)
  have tgt : R.classes.TargetTest (pair (D := C.atlas.table) (x := x) (s := s) h)
      (Rational.test C.ord.m.ordinary (C.ord.target h.1.val h.2.val)) :=
    R.classes.targetTest_of_product R.product (C.atlas.target_apply C.ord h)
  have eq := orderedOrbital R.classes src tgt
  refine ⟨fun j => ?_, (C.embedding f h).trans (eq.2.2 Transfer.matching).symm⟩
  have n := ((Transfer.matching C.ord.m.X.G C.ord.m.H C.ord.m.H C.ord.m.X.α
    (Iso.refl C.ord.m.H) (Iso.refl C.ord.m.H) C.ord.m.N C.ord.m.X.D C.ord.m.E
    C.ord.m.S C.ord.m.A C.ord.m.measures).2.2 C.ord.m.X.d C.ord.m.conv C.ord.m.reps).1
    j (C.ord.m.reps j) (C.ord.m.S.representatives j.val) (C.ord.source f)
    (Rational.test C.ord.m.ordinary (C.ord.target h.1.val h.2.val))
  refine (eq.1 j).1.trans (Eq.trans ?_ n.2.symm)
  exact congrArg (fun c : ℂ => c * Transfer.transferSum C.ord.m.X.D
    (Transfer.rawFactor C.ord.m.A) j.val (C.ord.m.reps j) (C.ord.source f)) (R.scale j)

/-- Choose one regular matching row over each ordered class. -/
def pick (δ : R.O.Regular) := (R.classes.covers δ).choose

def point (δ : R.O.Regular) : (R.ambient.m R.ambient.e).regular :=
  (R.coord.row (R.pick δ)).choose

theorem evaluate (f : B.S.Test (B.P x).group) (δ : R.O.Regular) :
    (B.group x).orbital (R.O.source δ) f =
      (R.ambient.m R.ambient.e).row (R.point δ)
        ((Datum.testCast R.coord.source).symm (C.ord.source f)) := by
  let h : (C.atlas.table.E x s).Tests := ⟨Atlas.factorTarget (D.choice x s).pos 0,
    Atlas.factorTarget (D.choice x s).neg 0⟩
  have raw := (R.paired f h).1 (R.pick δ)
  have er : R.classes.row (R.pick δ) = δ := (R.classes.covers δ).choose_spec
  rw [er] at raw
  have eq := (R.coord.row (R.pick δ)).choose_spec
    ((Datum.testCast R.coord.source).symm (C.ord.source f))
  exact raw.trans (eq.trans (congrArg
    ((C.ord.m.A.matching C.ord.m.X.d C.ord.m.conv C.ord.m.reps).row (R.pick δ))
    ((Datum.testCast R.coord.source).apply_symm_apply (C.ord.source f)))).symm

/-- Supported source tests give exactly the diagram's row vectors. -/
theorem range (ep : B.TrivialEndpoint) (v : R.O.Regular → ℂ) :
    (∃ f, B.S.Support (B.P x) s f ∧ ∀ δ, (B.group x).orbital (R.O.source δ) f = v δ) ↔
    (∃ g, ∀ δ, (R.ambient.m R.ambient.e).row (R.point δ) g = v δ) := by
  constructor
  · rintro ⟨f,_,hf⟩
    exact ⟨_,fun δ => (R.evaluate f δ).symm.trans (hf δ)⟩
  · rintro ⟨g,hg⟩
    obtain ⟨f,hf⟩ := (C.source_bijective ep).2 (Datum.testCast R.coord.source g)
    have e : (Datum.testCast R.coord.source).symm (C.ord.source f.val) = g :=
      (Datum.testCast R.coord.source).symm_apply_eq.mpr hf
    refine ⟨f.val,f.property,fun δ => (R.evaluate f.val δ).trans ?_⟩
    exact (congrArg ((R.ambient.m R.ambient.e).row (R.point δ)) e).trans (hg δ)

/-- Simultaneous transfer data for the unchanged choice, on the atlas
table with its two genuine principal matching predicates. -/
def chart (ep : B.TrivialEndpoint) :
    Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,t,t,d} C.atlas.table x s where
  O := R.O
  realizes f _ h := (R.paired f h).2
  ambient := R.ambient
  point := R.point
  source := R.range ep
  pos := R.pos.principal
  neg := R.neg.principal

end ReferenceData
end Charts
end Langlands.Endoscopy.Classification.PacketTable.Orbital
