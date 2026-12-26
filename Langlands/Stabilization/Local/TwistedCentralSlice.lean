import Langlands.Stabilization.Local.TwistedCentral

/-! # The compact height cut and the integral over the auxiliary center -/

noncomputable section
open Classical MeasureTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Y : StableSpace F}
  {N : Type} [PartialOrder N] [Fintype N] {B : CentralTower Y N}
  {D : PointFamily.{w} B.levi} {S : CompactSystem (fun g => (B.W g).space.tests)}
  {H : PointLaws D S}

namespace CentralTower.Laws
variable (A : CentralTower.Laws H)

def lift (g : N) (u : B.TestsAt g) : (B.W g).space.tests.Test :=
  ((A.relations g).1 u).choose

/-- Evaluation by integration with the auxiliary character. -/
def average (g : N) (u : B.TestsAt g) (p : rationalPoints Y.J) : ℂ :=
  ∫ z, CentralTower.value D S g (A.lift g u) (B.center z * p) * (B.χ z : ℂ) ∂B.dz

end CentralTower.Laws

def TwistedCentralSliceStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Y : StableSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {B : CentralTower Y N}
    {D : PointFamily.{w} B.levi} {S : CompactSystem (fun g => (B.W g).space.tests)}
    {H : PointLaws D S} (A : CentralTower.Laws H) (g : N)
    (u : B.TestsAt g) (b : HeightImage (B.V g).φ → ℂ), (Function.support b).Finite →
    ∃ v : SchwartzBruhat (rationalPoints (B.V g).J),
      (∀ x, v x = b ((twistedHeight (B.V g).φ).height x) * u.val x) ∧
      ∀ p : rationalPoints Y.J, CentralTower.value D S g v p =
        b (imageHeight B.levi p g) * A.average g u p

end Langlands.Stabilization.Local.Twisted
