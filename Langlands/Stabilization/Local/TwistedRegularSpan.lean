import Langlands.Stabilization.Local.TwistedConditional
import Langlands.Stabilization.Local.Weighted.OrbitTransportStatement
import Langlands.Stabilization.Local.Weighted.OrbitCharacterStatement

/-! # Regular support and the measured comparison -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v w

/-- Normalized evaluations at points strongly regular in the ambient space,
viewed as geometric distributions on the Levi. -/
def regularEvaluations {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (L : SourceLevi X M) : Set (sourceGeom M) :=
  {d | ∃ p : L.L.regular, d.val = M.tests.eval p.val}

def TwistedRegularSpanStatement : Prop :=
  OrbitTransportLaws.{v} → OrbitCharacterLaws.{v} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (L : SourceLevi X M) {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
    {G : N → SourceSpace F} {U : ∀ g, SourceLevi (G g) M}
    {D : PointFamily.{v} U} (P : PointMeasures D), P.Presentation →
    (∀ d : sourceGeom M, d.val ∈ regularGeom L ↔
      d ∈ Submodule.span ℂ (regularEvaluations L)) ∧
    ∀ {t : LocalTriplet X} (C : ComparisonInputs t L),
      (EndoscopicWeightedIdentityRegular C ↔ regularRow C = 0) ∧
      ∀ {S : CompactSystem (fun g => (G g).tests)}
        {H : PointLaws D S} {O : OrdinaryMaps H} {A : StableCoordinates M}
        (R : MeasuredPair.{v,w} C A P O), R.OnRegular

end Langlands.Stabilization.Local.Twisted
