import Langlands.Stabilization.Local.Weighted.ModifiedDescent
import Langlands.Stabilization.Local.TwistedSingular
import Langlands.Endoscopy.Weighted.LogCharts

/-! # Uniform analytic estimates for modified sums from Arthur charts on the faces -/

noncomputable section
open Filter Topology Classical MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local
open GMFamily HarmonicAnalysis Twisted
open Endoscopy.Weighted.LogGerm (Torus IsRadius)
open Endoscopy.Weighted.Unramified (chartFunctions)
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace twistedPointTotallyDisconnected

universe w

/-- II.1.5 from the logarithmic charts of II.1.2 for the face sums.
The exponent is chosen before the torus, the scale, the point and the test. -/
def FaceChartEstimateLaws : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [MeasurableSpace F] [BorelSpace F]
    [IsUltrametricDist F] [ProperSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] (D : ℕ), ∃ s : ℝ, 0 < s ∧
  ∀ {X M : SourceSpace F} {L : SourceLevi X M} {p : rationalPoints M.G}
    (A : PointPerturbation.{w} L p) (Q : ArthurCorrection A.jordan A.R A.a)
    (B : ∀ S, PerturbationFace A.D A.jordan A.C A.measure X.D.ω S)
    (hω : Continuous (fun g => (X.D.ω g : ℂ))) (r : Torus F A.T → ℝ),
    let U := (restrictedRoots A.a A.R).erase 0
    let l := 𝓝[A.directions] (1 : Torus F A.T)
    let W := fun f => correctedSum A.R A.a (A.modifiedFamily Q) (A.level f)
    let K := A.modifiedValue Q
    let V := Submodule.span ℂ (chartFunctions r D)
    IsRadius r → (∀ α ∈ U, A.D.χ α ≠ 0) →
    IndivisibleSystem Q.roots (indivisibleRoots Q.roots) →
    (∀ α ∈ indivisibleRoots U, ∀ n : ℕ, 0 < n → n • α ∈ U → A.D.χ (n • α) = n • A.D.χ α) →
    (∀ f : SchwartzBruhat (rationalPoints X.G), ∀ᶠ t in l,
      FaceExpansion Q (splitAt A.D A.jordan Q) B t ∧
      (∀ L, Integrable (A.D.density X.D.ω A.C f t L) A.measure.ν) ∧
      ∀ S, (B S).Compatible t ∧ ∀ j, Integrable ((B S).density f t j) A.measure.ν) →
    (∀ (f : X.tests.Test) (S : faces A.R A.a), ∃ g ∈ V, (B S).sum hω f =ᶠ[l] g) →
    A.Converges Q ∧ ∀ f : X.tests.Test,
      (∃ g ∈ V, W f =ᶠ[l] g ∧ K f = g 1) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ t in l, ‖K f - W f t‖ ≤ c * r t ^ s) ∧
      ∀ b, K ((twistedHeight X.α).compactCut b f) =
        b ((twistedHeight X.α).height (L.L.chart.j p)) * K f

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.FaceChartEstimateLaws
