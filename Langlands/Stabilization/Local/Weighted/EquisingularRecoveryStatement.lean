import Langlands.Stabilization.Local.TwistedSingular
import Langlands.TraceFormula.Local.ArthurRecoveryStatement
import Langlands.TraceFormula.Local.ArthurRegularityStatement
import Langlands.TraceFormula.Local.EquisingularSupportStatement
import Langlands.TraceFormula.Local.EquisingularCriterionStatement

/-! # Stationarity of the modified sum in the equisingular case -/

noncomputable section
open Filter Topology Classical MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local
open GMFamily HarmonicAnalysis Twisted
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace twistedPointTotallyDisconnected

universe w

def EquisingularRecoveryLaws : Prop :=
  EquisingularCriterionStatement.{0,w,w} → EquisingularSupportStatement.{0,w,w} →
  ArthurRegularityStatement.{0,w} → ArthurRecoveryStatement.{0,w} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {p : rationalPoints M.G} (A : PointPerturbation.{w} L p)
    (Q : ArthurCorrection A.jordan A.R A.a)
    (B : PointCentralizer X.α (A.D.A.point p)) (hs : A.D.A.EquisingularAt B)
    (h : neutralPoints B.i = A.D.stabilizer A.C),
    Q.roots = ∅ → ∀ f : SchwartzBruhat (rationalPoints X.G),
    let W := correctedSum A.R A.a (A.modifiedFamily Q) (A.level f)
    let J := A.D.A.equisingularJ volume A.jordan B hs (h ▸ A.measure) X.D.ω f
    (∀ᶠ t in 𝓝 (1 : Torus F A.T), ∀ l,
      A.D.density X.D.ω A.C f t l = A.D.density X.D.ω A.C f 1 l ∧
      A.D.perturbedJ A.jordan A.C A.measure X.D.ω f t l =
        A.D.perturbedJ A.jordan A.C A.measure X.D.ω f 1 l) ∧
    (∀ t, W t = A.D.arthurSum A.jordan Q A.C A.measure X.D.ω f t) ∧
    (∀ᶠ t in 𝓝 (1 : Torus F A.T), W t = J) ∧
    Tendsto W (𝓝[A.directions] 1) (𝓝 J) ∧ A.modifiedValue Q f = J

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.EquisingularRecoveryLaws
