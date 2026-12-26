import Langlands.Stabilization.Local.TwistedCentralTransfer

/-! # The compact stable subtraction with measured auxiliary inputs -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Data Endoscopy.Parameter Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local.Weighted CompactSystem
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Y : StableSpace F}

/-- Data at one node, before forming any invariant or stable compact integral. -/
structure MeasuredNode (Y : StableSpace F) where
  N : Type
  [order : PartialOrder N]
  [top : OrderTop N]
  [finite : Fintype N]
  B : CentralTower Y N
  D : PointFamily.{w} B.levi
  S : CompactSystem (fun g => (B.W g).space.tests)
  H : PointLaws D S
  A : CentralTower.Laws H
  P : PointMeasures D
  pres : P.Presentation
  C : AuxiliaryCuts Y
  desc : C.Descent P
  t : LocalTriplet (B.W ⊤).space
  inner : t.Inner
  dual : TwistedMatrixLGroup (WeilAt F)
  untwisted : dual.twist = 1
  principal : EndoscopicDatum dual (fun _ => 1)
  unit : principal.s = 1
  elliptic : principal.IsElliptic
  index : matrixCenterIndex principal = 1
  E : CentralParameters (B.W ⊤).space dual (fun _ => 1) 1 true
  ambient : E.G.twist = 1

attribute [instance] MeasuredNode.order MeasuredNode.top MeasuredNode.finite

namespace MeasuredNode
variable (R : MeasuredNode.{w} Y)

abbrev target := R.B.V ⊤

def pair (s : R.E.K) : EllipticPair (WeilAt F) where
  ambient := R.E.G
  a := R.E.placement.identify ∘ (fun _ => 1)
  D := R.E.attached (R.E.rep s)
  elliptic := R.E.elliptic s
  levi := R.dual
  b := fun _ => 1
  E := R.principal
  leviElliptic := R.elliptic

end MeasuredNode

/-- Only the elliptic nonidentity parameters occur, with transfer on the upper groups. -/
structure MeasuredTree (Y : StableSpace F) where
  Node : Type
  R : Node → MeasuredNode.{w} Y
  child : ∀ i, (R i).E.K → Node
  smaller : ∀ i s, (R (child i s)).t.dimSC < (R i).t.dimSC
  matchAt : ∀ i s, CentralMatching (R i).A ⊤ ((R i).E.entry s) (R (child i s)).target

namespace MeasuredTree
variable (T : MeasuredTree.{w} Y)

abbrev ordinary (i : T.Node) := auxOrdinary (T.R i).target
abbrev stableTests (i : T.Node) := (T.R i).target.tests

/-- Quotient maps, transfers and ordinary terms characterized on representatives. -/
structure Construction where
  π : ∀ i, (T.ordinary i).Q →ₗ[ℂ] (T.stableTests i).Q
  onto : ∀ i, Function.Surjective (π i)
  quotient : ∀ i u, π i ((T.ordinary i).classOf u) = (T.stableTests i).classOf u
  tr : ∀ i s, (T.ordinary i).Q →ₗ[ℂ] (T.stableTests (T.child i s)).Q
  isTransfer : ∀ i s, (T.matchAt i s).rows.IsTransfer (tr i s)
  averages : ∀ i s, (T.matchAt i s).Commutes (tr i s)
  base : ∀ i, stableGeom Y →ₗ[ℂ] Dist (T.ordinary i)
  evaluates : ∀ i, (T.R i).A.Evaluates (T.R i).P (T.R i).C ⊤ (base i)

namespace Construction
variable {T} (R : T.Construction)

def system : StableSystem.{0,0,0,0,0} T.ordinary T.stableTests (WeilAt F) where
  proj := R.π
  onto := R.onto
  dim i := (T.R i).t.dimSC
  Proper i := (T.R i).E.K
  child := T.child
  smaller := T.smaller
  pair i := (T.R i).pair
  rows i s := (T.matchAt i s).rows
  transfer := R.tr
  isTransfer := R.isTransfer

def row (i : T.Node) : stableGeom Y →ₗ[ℂ] Dist (T.stableTests i) :=
  (R.system.stable (fun j => (R.base j).flip) i).flip

def raw (d : stableGeom Y) : Row T.ordinary ℂ :=
  R.system.stableIntegral (fun j => R.base j d)

end Construction
end MeasuredTree

def TwistedSubtractionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Y : StableSpace F} (T : MeasuredTree.{w} Y),
    ∃ R : T.Construction, (∀ R' : T.Construction, R' = R) ∧
      (∀ d i x, R.raw d i x = R.base i d x - ∑ s : (T.R i).E.K,
        R.system.coeff i s • R.row (T.child i s) d (R.tr i s x)) ∧
      (∀ d (r : Row T.stableTests ℂ), R.system.Formula (fun i => R.base i d) r ↔
        (∀ i, R.system.Descends (fun j => R.base j d) i) ∧ r = fun i => R.row i d) ∧
      ∀ i,
        (∀ f, ∃ Ω : Set (rationalPoints Y.H), IsCompact Ω ∧
          ∀ d O, StableSupport Y d O →
            Disjoint O (saturation (Conjugators (rationalTwist Y.θ)) Ω) → R.raw d i f = 0) ∧
        ∀ f, ∃ Ω : Set (rationalPoints Y.H), IsCompact Ω ∧
          ∀ d O, StableSupport Y d O →
            Disjoint O (saturation (Conjugators (rationalTwist Y.θ)) Ω) → R.row i d f = 0

end Langlands.Stabilization.Local.Twisted
