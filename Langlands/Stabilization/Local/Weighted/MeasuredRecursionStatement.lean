import Langlands.Stabilization.Local.Weighted.MeasuredRecursion

/-! # Construction of the compact invariant row and its almost compact extension -/

noncomputable section
open Classical
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer HarmonicAnalysis
open Endoscopy.Weighted.OrbitalGerm WeightedPadic Twisted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w

def MeasuredRecursionLaws : Prop :=
  PaleyWienerRealizationStatement.{0,0,0,0,0,0,0,0} →
  WeightedCharacterPhiStatement.{0,0,0,0,0,0} → HeightCoordinatesStatement.{0,0,0,0,0,0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
    {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L} (P : PointMeasures D)
    (g : N) (R : ProperRows (L g)),
    P.Presentation →
    (∀ p f, P.weighted g (P.generator p) f = D.value p g f) ∧
    (∃ h : R.Realized,
      (∀ l, (∀ f q, (R.spectrum l).Matches f q ↔ q = R.phi h l f) ∧
        (Twisted.chart (R.levis l).Y).UniformAlmostLevel (Twisted.chart (G g)) (R.phi h l) ∧
        (Twisted.chart (R.levis l).Y).AlmostHeight (Twisted.chart (G g))
          (leviHeight (R.levis l).upper.L) (R.phi h l)) ∧
      ∀ {Y : Type} (δ : Y → Module.End ℂ (G g).tests.Test),
        (G g).tests.kernel ≤ ⨆ y, LinearMap.range (δ y) →
        (∀ p y f, D.value p g (δ y f) =
          ∑ l, R.lower l (P.generator p) (R.phi h l (δ y f))) →
        (∀ l p x, (sourceChart (R.levis l).Y).component
          ((twistedHeight (R.levis l).Y.α).height ((R.levis l).lower.L.chart.j p)) x = 0 →
            R.lower l (P.generator p) x = 0) →
        ∃ hd : R.Descends h (P.weighted g),
          let I := R.inputs h (P.weighted g) hd
          (∀ p b f, I.row (P.generator p)
              ((G g).tests.classOf ((twistedHeight (G g).α).compactCut b f)) =
            b (imageHeight L p g) * I.row (P.generator p) ((G g).tests.classOf f)) ∧
          (∃! U, ExtendsWeighted (sourceChart (G g)) I.row U) ∧
          ∀ U : Dist M.tests →ₗ[ℂ] Dist (G g).tests,
            MeasuredAgreement M (G g) (sourceGeom M) U I.integral ↔
              ∀ p (f : (G g).tests.Test)
                (q : ∀ l, (sourceChart (R.levis l).Y).almost.Q),
                (∀ l, (R.spectrum l).Matches f (q l)) →
                U (P.generator p).val ((G g).tests.classOf f) =
                  D.value p g f - ∑ l, R.lower l (P.generator p) (q l))

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.MeasuredRecursionLaws
