import Langlands.Stabilization.Local.Weighted.CoverDensityStatement
import Langlands.Stabilization.Local.Weighted.CoverHeightsStatement
import Langlands.Stabilization.Local.Weighted.CoverConstantStatement
import Langlands.Stabilization.Local.TwistedSingular
import Langlands.TraceFormula.Local.ArthurTermsStatement

/-! # Change of covering for each term in a central perturbation -/

noncomputable section
open Classical MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local
open QuotientIntegration HarmonicAnalysis GMFamily Twisted
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace twistedPointTotallyDisconnected

universe w

namespace CentralCoverChart

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G S M N : SourceSpace F}

/-- Identify the Levi indices and match Iwasawa factors both in the initial
Levi and in each strictly larger Levi. -/
structure LeviHeights (C : CentralCoverChart G S) {L : SourceLevi G M} {K : SourceLevi S N}
    {p : rationalPoints M.G} {a : rationalPoints N.G} (A : PointPerturbation.{w} L p)
    (B : PointPerturbation.{w} K a) (u : rationalPoints M.G)
    (j : leviSpaces A.R A.a ≃ leviSpaces B.R B.a) : Prop where
  base : ∀ l, l.val = A.a ↔ (j l).val = B.a
  small : ∃ r e, C.IwasawaMatch A.D.A.toParabolicHeights B.D.A.toParabolicHeights
    volume volume u r e
  large : ∀ l, l.val ≠ A.a → ∃ r e,
    C.IwasawaMatch (A.D.larger l).heights.toParabolicHeights
      (B.D.larger (j l)).heights.toParabolicHeights volume volume
      (rationalPoints.map (A.D.larger l).incl u) r e

/-- Projection of the moving central points, membership of the translated
point in the star Levi neighborhood and the discriminant comparison. -/
def MovingPoint (D : CentralCoverChart M N) {L : SourceLevi G M} {K : SourceLevi S N}
    {p : rationalPoints N.G} (A : PointPerturbation.{w} L (D.proj p))
    (B : PointPerturbation.{w} K p) (t : Torus F A.T) (s : Torus F B.T) : Prop :=
  D.proj (B.D.cen s) = A.D.cen t ∧ B.D.cen s * p ∈ D.upstairs ∧
    sqrtDiscriminant S.α (B.D.A.point (B.D.cen s * B.jordan.s)) =
      sqrtDiscriminant G.α (A.D.A.point (A.D.cen t * A.jordan.s))

end CentralCoverChart

/-- MW III.3.3, change of variables for all terms of the perturbed sum.
The Levi normalizing factor and the measures are fixed as the points move. -/
def CoverPerturbedLaws : Prop :=
  ArthurTermsStatement.{w} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S M N : SourceSpace F}
    (C : CentralCoverChart G S) (D : CentralCoverChart M N)
    (L : SourceLevi G M) (K : SourceLevi S N), C.LeviPassage D L K → C.fullImage.Normal →
    (∀ y ∈ C.upstairs, ∀ x, x⁻¹ * y * x ∈ C.upstairs) →
    ∀ (U : Finset (rationalPoints M.G)), D.Representatives U →
    ∀ (p : rationalPoints N.G) (A : PointPerturbation.{w} L (D.proj p))
      (K' : rationalPoints M.G → SourceLevi S N) (B : ∀ u, PointPerturbation.{w} (K' u) p)
      (j : ∀ u, leviSpaces A.R A.a ≃ leviSpaces (B u).R (B u).a),
    A.D.HasAdjointWeights → D.Z ≤ neutralPoints A.C.i →
    C.CommonSheets L U (A.D.stabilizer A.C) A.measure.ν
      (fun u => (B u).D.stabilizer (B u).C) (fun u => (B u).measure.ν) →
    (∀ u ∈ U, (K' u).L.chart.j = K.L.chart.j ∧ C.LeviHeights A (B u) u (j u)) →
    ∀ (f : SchwartzBruhat (rationalPoints G.G))
      (φ : rationalPoints M.G → SchwartzBruhat (rationalPoints S.G)),
    (∀ u ∈ U, ∀ y ∈ C.upstairs, φ u y = f ((L.L.chart.i u)⁻¹ * C.proj y * L.L.chart.i u)) →
    ∀ᶠ t in 𝓝[A.directions] 1, ∀ s : ∀ u, Torus F (B u).T,
    (∀ u ∈ U, D.MovingPoint A (B u) t (s u)) → ∀ l,
      (D.doubleCount (neutralPoints A.C.i) : ℂ)⁻¹ *
        A.D.perturbedJ A.jordan A.C A.measure G.D.ω f t l =
        (U.card : ℂ)⁻¹ * ∑ u ∈ U, (G.D.ω (L.L.chart.i u) : ℂ) *
          (B u).D.perturbedJ (B u).jordan (B u).C (B u).measure S.D.ω (φ u) (s u) (j u l)

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.LeviHeights
#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.MovingPoint
#check Langlands.Stabilization.Local.Weighted.CoverPerturbedLaws
end Langlands.Stabilization.Local.Weighted
