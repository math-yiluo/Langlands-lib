import Langlands.Stabilization.Local.Weighted.SpectralPhi
import Langlands.Stabilization.Local.TwistedRows

/-! # Spectral determination of the proper Levi terms in the invariant row -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm WeightedPadic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

/-- MW II.1.6 and the height multiplier in II.1.7(1), from the spectral
localization, extension and coordinate theorems. -/
def SpectralPhiLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F),
    (IsConnectedReductive X.G → Nonempty (SpectralFrame X)) ∧
    (PaleyWienerRealizationStatement.{0,0,0,0,0,0,0,0} →
    WeightedCharacterPhiStatement.{0,0,0,0,0,0} → HeightCoordinatesStatement.{0,0,0,0,0,0} →
    (∀ (Y : SourceSpace F) (L : SourceLevi X Y) (S : LeviSpectrum L), S.Conditions →
      ∃ T : X.tests.Test →ₗ[ℂ] (sourceChart Y).almost.Q,
        (∀ f q, S.Matches f q ↔ q = T f) ∧
        (Twisted.chart Y).UniformAlmostLevel (Twisted.chart X) T ∧
        (Twisted.chart Y).AlmostHeight (Twisted.chart X) (leviHeight L.L) T) ∧
    ∀ (M : SourceSpace F) (L : SourceLevi X M) (I : InvariantInputs L)
      (S : ∀ l, LeviSpectrum (I.levis l).upper), (∀ l, (S l).Conditions) →
      (∀ l f, (S l).Matches f (I.φ l f)) →
      ∀ U : Dist M.tests →ₗ[ℂ] Dist X.tests,
        MeasuredAgreement M X (sourceGeom M) U I.integral ↔
          ∀ (R : sourceGeom M) (f : X.tests.Test)
            (q : ∀ l, (sourceChart (I.levis l).Y).almost.Q),
            (∀ l, (S l).Matches f (q l)) →
            U R.val (X.tests.classOf f) = I.J R f - ∑ l, I.lower l R (q l))

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.SpectralPhiLaws
