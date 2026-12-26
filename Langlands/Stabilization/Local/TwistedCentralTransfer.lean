import Langlands.Stabilization.Local.TwistedCentralStable

/-! # Transfer on ordinary auxiliary orbital classes -/

noncomputable section
open Classical MeasureTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Y Z : StableSpace F}
  {N : Type} [PartialOrder N] [Fintype N] {B : CentralTower Y N}
  {D : PointFamily.{w} B.levi} {S : CompactSystem (fun g => (B.W g).space.tests)}
  {H : PointLaws D S}

/-- Two successive central quotients in compatible rational coordinates. -/
structure TargetAverage (B : CentralTower Y N) (Q Z : StableSpace F) where
  upper : rationalPoints Z.J ≃ₜ* rationalPoints Q.J
  twist : ∀ x, upper (rationalPoints.map Z.φ.hom x) = rationalPoints.map Q.φ.hom (upper x)
  down : rationalPoints Q.H →* rationalPoints Z.H
  continuous : Continuous down
  onto : Function.Surjective down
  project : ∀ x, down (Q.E.project (upper x)) = Z.E.project x
  center : B.Z →* rationalPoints Z.E.C.toGrp
  centerContinuous : Continuous center
  character : ∀ z, Z.S.χ (center z) = B.χ z
  injective : Function.Injective (fun z : B.Z => Q.E.project (upper (Z.E.includeCenter (center z))))
  range : Set.range (fun z : B.Z => Q.E.project (upper (Z.E.includeCenter (center z)))) =
    (down.ker : Set (rationalPoints Q.H))
  avg : Q.E.testSpace Q.S.χ →ₗ[ℂ] Z.E.testSpace Z.S.χ
  integral : ∀ (u : Q.E.testSpace Q.S.χ) x,
    Integrable (fun z => u.val (upper (Z.E.includeCenter (center z) * x)) * (B.χ z : ℂ)) B.dz ∧
    (avg u).val x = ∫ z, u.val (upper (Z.E.includeCenter (center z) * x)) * (B.χ z : ℂ) ∂B.dz

/-- Matching after both character projections, on tests representing the upper transfer. -/
structure CentralMatching (A : CentralTower.Laws H) (g : N)
    (e : LocalWeightedDatum (B.W g).space (WeilAt F)) (Z : StableSpace F) where
  target : TargetAverage B e.Y Z
  rows : Matching (auxOrdinary (B.V g)) Z.tests
  separates : rows.Determines
  compatibility : ∀ f u, e.Y.tests.classOf u = e.transfer ((B.W g).space.tests.classOf f) →
    ∀ j : rows.regular, Z.tests.orbital j.val (target.avg u) = rows.row j (A.proj g f)

namespace CentralMatching
variable {A : CentralTower.Laws H} {g : N}
  {e : LocalWeightedDatum (B.W g).space (WeilAt F)}

def Commutes (R : CentralMatching A g e Z)
    (T : (auxOrdinary (B.V g)).Q →ₗ[ℂ] Z.tests.Q) : Prop :=
  ∀ f u, e.Y.tests.classOf u = e.transfer ((B.W g).space.tests.classOf f) →
    T ((auxOrdinary (B.V g)).classOf (A.proj g f)) = Z.tests.classOf (R.target.avg u)

end CentralMatching

def TwistedCentralTransferStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Y Z : StableSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {B : CentralTower Y N}
    {D : PointFamily.{w} B.levi} {S : CompactSystem (fun g => (B.W g).space.tests)}
    {H : PointLaws D S} {A : CentralTower.Laws H} {g : N}
    {e : LocalWeightedDatum (B.W g).space (WeilAt F)} (R : CentralMatching A g e Z),
    R.rows.ExistsMatches ∧
    (∃! T, R.rows.IsTransfer T) ∧
    ∀ T, R.rows.IsTransfer T ↔ R.Commutes T

end Langlands.Stabilization.Local.Twisted
