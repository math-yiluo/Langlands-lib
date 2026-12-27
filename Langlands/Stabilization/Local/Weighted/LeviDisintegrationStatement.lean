import Langlands.Stabilization.Local.Weighted.LeviSlices
import Langlands.Analysis.Local.QuotientOrbitalInStages

/-! # Weighted orbital integration through the rational Levi -/

noncomputable section
open Classical MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local
open GMFamily HarmonicAnalysis QuotientIntegration Twisted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace twistedPointTotallyDisconnected

universe w

/-- Disintegrate the point integral at parameter one with the same Haar
measure on the neutral centralizer on both sides. -/
def LeviDisintegrationLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {p : rationalPoints M.G} (A : PointPerturbation.{w} L p)
    (m : OrbitMeasure M.D.dg (neutralPoints A.C.i))
    (n : OrbitMeasure X.D.dg (leviImage L)) [SFinite n.ν],
    MeasurePreserving A.transport m.dh A.measure.dh →
    MeasurePreserving L.L.chart.i.toMonoidHom.rangeRestrict M.D.dg n.dh →
    ∀ r : ℂ, (sqrtDiscriminant X.α (A.D.A.point A.jordan.s) : ℂ) =
      r * sqrtDiscriminant M.α A.jordan.s →
    ∀ (l : leviSpaces A.R A.a) (f : SchwartzBruhat (rationalPoints X.G)),
    StronglyMeasurable (A.D.density X.D.ω A.C f 1 l) →
    Integrable (A.D.density X.D.ω A.C f 1 l) A.measure.ν →
    ∃ v : LeftQuotient (leviImage L) → ℂ, Integrable v n.ν ∧
      (∀ g, v (leftQuotientMap (leviImage L) g) =
        r * (X.D.ω g : ℂ) * A.D.weight l g * A.orbital m (conjugateLeviTest L g f)) ∧
      A.D.perturbedJ A.jordan A.C A.measure X.D.ω f 1 l = ∫ q, v q ∂n.ν

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.LeviDisintegrationLaws
