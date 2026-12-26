import Langlands.Stabilization.Local.TwistedCentralSlice

/-! # Central averaging on upper geometric distributions -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Y : StableSpace F}
  {N : Type} [PartialOrder N] [Fintype N] {B : CentralTower Y N}
  {D : PointFamily.{w} B.levi} {S : CompactSystem (fun g => (B.W g).space.tests)}
  {H : PointLaws D S}

/-- The character relations on measured geometric generators of the upper Levi. -/
def CentralTower.relations (B : CentralTower Y N) {D : PointFamily.{w} B.levi}
    (P : PointMeasures D) : Submodule ℂ (sourceGeom B.U.space) :=
  Submodule.span ℂ {d | ∃ (p : rationalPoints Y.J) (z : B.Z),
    d = P.generator (B.center z * p) - (B.χ z : ℂ)⁻¹ • P.generator p}

def TwistedCentralGeomStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Y : StableSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {B : CentralTower Y N}
    {D : PointFamily.{w} B.levi} {S : CompactSystem (fun g => (B.W g).space.tests)}
    {H : PointLaws D S} (A : CentralTower.Laws H) (P : PointMeasures D),
    P.Presentation → ∀ g,
    ∃ I : sourceGeom B.U.space →ₗ[ℂ] Module.Dual ℂ (B.TestsAt g),
      (∀ p u, I (P.generator p) u = A.average g u p) ∧
      (∀ J : sourceGeom B.U.space →ₗ[ℂ] Module.Dual ℂ (B.TestsAt g),
        (∀ p u, J (P.generator p) u = A.average g u p) → J = I) ∧
      B.relations P ≤ LinearMap.ker I ∧
      (∀ u, ∃ Ω : Set (rationalPoints Y.H), IsCompact Ω ∧
        ∀ d O, Carried (M := B.U.space) d O →
          Disjoint (Y.E.project '' O) (saturation (Conjugators (rationalTwist Y.θ)) Ω) →
          I d u = 0) ∧
      ∀ (u : B.TestsAt g) (c : rationalPoints B.U.space.G →₀ ℂ)
        (b : HeightImage (B.V g).φ → ℂ), (Function.support b).Finite →
        (∀ p ∈ c.support, b (imageHeight B.levi p g) = 1) →
        ∀ v : HarmonicAnalysis.SchwartzBruhat (rationalPoints (B.V g).J),
          (∀ x, v x = b ((twistedHeight (B.V g).φ).height x) * u.val x) →
          I (P.combine c) u = P.compact S g (P.combine c) ((B.W g).space.tests.classOf v)

end Langlands.Stabilization.Local.Twisted
