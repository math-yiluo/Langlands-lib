import Langlands.Stabilization.Local.Weighted.CoverDensityStatement
import Langlands.Stabilization.Local.Weighted.CoverHeightsStatement
import Langlands.Stabilization.Local.Weighted.CoverConstantStatement

/-! # Passage to a central covering for equisingular weighted orbital integrals -/

noncomputable section
open Classical MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local
open QuotientIntegration HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace twistedPointTotallyDisconnected

universe w

/-- MW III.3.3, the equisingular case on a measured orbital generator.
The star parabolic heights may use a different compact for each representative. -/
def CoverEquiLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S M N : SourceSpace F}
    (C : CentralCoverChart G S) (D : CentralCoverChart M N)
    (L : SourceLevi G M) (K : SourceLevi S N), C.LeviPassage D L K → C.fullImage.Normal →
    (∀ y ∈ C.upstairs, ∀ x, x⁻¹ * y * x ∈ C.upstairs) →
    ∀ (U : Finset (rationalPoints M.G)), D.Representatives U →
    ∀ {I J : Type w} [Finite I] [Finite J]
    {V W : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    (A : ParabolicHeights G.α M.α I V) (B : rationalPoints M.G → ParabolicHeights S.α N.α J W)
    (dV : Measure V) [dV.IsAddHaarMeasure] (dW : Measure W) [dW.IsAddHaarMeasure],
    A.parabolic A.base = L.L →
    (∀ u ∈ U, ((B u).parabolic (B u).base).chart.j = K.L.chart.j ∧
      ∃ r e, C.IwasawaMatch A (B u) dV dW u r e) →
    ∀ p ∈ D.upstairs, ∀ (H : PointCentralizer M.α (D.proj p))
      (Y : A.Jordan (D.proj p)) (Z : ∀ u, (B u).Jordan p)
      (R : PointCentralizer G.α (A.point (D.proj p))) (hs : A.EquisingularAt R)
      (Q : ∀ u, PointCentralizer S.α ((B u).point p)) (ht : ∀ u, (B u).EquisingularAt (Q u))
      (m : OrbitMeasure G.D.dg (neutralPoints R.i))
      (n : ∀ u, OrbitMeasure S.D.dg (neutralPoints (Q u).i)),
    D.Z ≤ neutralPoints H.i → neutralPoints R.i = (neutralPoints H.i).map L.L.chart.i.toMonoidHom →
    C.CommonSheets L U (neutralPoints R.i) m.ν (fun u => neutralPoints (Q u).i) (fun u => (n u).ν) →
    (∀ u ∈ U, sqrtDiscriminant S.α ((B u).point (Z u).s) =
      sqrtDiscriminant G.α (A.point Y.s)) →
    ∀ (f : SchwartzBruhat (rationalPoints G.G))
      (φ : rationalPoints M.G → SchwartzBruhat (rationalPoints S.G)),
    (∀ u ∈ U, ∀ y ∈ C.upstairs, φ u y = f ((L.L.chart.i u)⁻¹ * C.proj y * L.L.chart.i u)) →
    (D.doubleCount (neutralPoints H.i) : ℂ)⁻¹ * A.equisingularJ dV Y R hs m G.D.ω f =
      (U.card : ℂ)⁻¹ * ∑ u ∈ U, (G.D.ω (L.L.chart.i u) : ℂ) *
        (B u).equisingularJ dW (Z u) (Q u) (ht u) (n u) S.D.ω (φ u)

#check Langlands.Stabilization.Local.Weighted.CoverEquiLaws
end Langlands.Stabilization.Local.Weighted
