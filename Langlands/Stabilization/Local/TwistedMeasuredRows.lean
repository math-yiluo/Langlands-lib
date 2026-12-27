import Langlands.Stabilization.Local.TwistedStableComparison

/-! # Endoscopic sums of measured compact stable integrals -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Y Z : StableSpace F}
  {X M : SourceSpace F} {e : LocalWeightedDatum M (WeilAt F)}

/-- A measured construction at a prescribed ambient target and its prescribed Levi inclusion. -/
structure MeasuredTarget (L : TargetLevi Z Y) where
  T : MeasuredTree.{w} Y
  root : T.Node
  ambient : (T.R root).target = Z
  levi : (ambient ▸ (T.R root).B.incl ⊤ : TargetLevi Z Y) = L
  P : BottomAverage (T.R root).B
  O : LowerChart Y
  realizes : P.Realizes O
  A : ∀ i, ProjectedTheta (T.R i) O
  comparison : ∀ (R : T.Construction) i, Nonempty (MeasuredComparison R A i)

namespace MeasuredTarget
variable {L : TargetLevi Z Y} (B : MeasuredTarget.{w} L)

def test (x : (B.T.stableTests B.root).Q) : Z.tests.Q :=
  B.ambient ▸ (x : (B.T.R B.root).target.tests.Q)

/-- Evaluate on all ordinary representatives of the stable test class. -/
def Evaluates (J : stableGeom Y →ₗ[ℂ] Dist Z.tests) : Prop :=
  ∀ (R : B.T.Construction) d x, J d (B.test (R.π B.root x)) = R.raw d B.root x

end MeasuredTarget

abbrev MeasuredFamily (A : AmbientTransfers X e) := ∀ j, MeasuredTarget.{w} (A.levi j)

def MeasuredAt {A : AmbientTransfers X e} (B : MeasuredFamily.{w} A) (J : A.Rows) : Prop :=
  ∀ j, (B j).Evaluates (J j)

def TwistedMeasuredRowsStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {e : LocalWeightedDatum M (WeilAt F)} (A : AmbientTransfers X e)
    (B : MeasuredFamily.{w} A),
    ∃ J : A.Rows, MeasuredAt B J ∧ (∀ J' : A.Rows, MeasuredAt B J' → J' = J) ∧
      StableRowSupport A J ∧
      (∀ (d : stableGeom e.Y) (f : X.tests.Q), A.individual J d.val f =
        ∑ j, ((matrixCenterIndex e.datum : ℂ) / (matrixCenterIndex (A.E.entry j).datum : ℂ)) *
          J j d ((A.E.entry j).transfer f)) ∧
      ∀ f, ∃ Ω : Set (rationalPoints e.Y.H), IsCompact Ω ∧
        ∀ d O, StableSupport e.Y d O →
          Disjoint O (saturation (Conjugators (rationalTwist e.Y.θ)) Ω) →
          A.individual J d.val f = 0

end Langlands.Stabilization.Local.Twisted
