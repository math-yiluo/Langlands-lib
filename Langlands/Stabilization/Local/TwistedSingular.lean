import Langlands.Stabilization.Local.TwistedPerturbation
import Langlands.Stabilization.Local.Weighted.CorrectedLimit
import Langlands.Stabilization.Local.Weighted.ModifiedRho

/-! # The modified point sum as a height-local input to the compact recursion -/

noncomputable section
open Filter Topology Classical MeasureTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local
open Langlands.Stabilization.Local.Weighted HarmonicAnalysis GMFamily
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {L : SourceLevi X M} {p : rationalPoints M.G}

namespace PointPerturbation
variable (A : PointPerturbation.{w} L p)

/-- The modified family of II.1.5 from the centralizer rank-one tests. -/
def modifiedFamily (Q : ArthurCorrection A.jordan A.R A.a) (t : Torus F A.T) :=
  correctionFamily A.a
    (modifiedRho (A.jordan.extensionLevi Q.K) Q.roots Q.U Q.tests
      (A.jordan.extensionUnipotent Q.K) A.a)
    (perturbationBase A.a F A.D.χ t)

/-- Extend the integrals by zero outside the Levi index to feed `correctedSum`. -/
def level (f : X.tests.Test) (t : Torus F A.T) (b : Submodule ℝ A.E) : ℂ :=
  if h : b ∈ leviSpaces A.R A.a then
    A.D.perturbedJ A.jordan A.C A.measure X.D.ω f t ⟨b, h⟩
  else 0

abbrev directions := offRootWalls A.R A.a F A.D.χ

/-- The analytic inputs concern the densities near the identity and the
scalar limit of the corrected sum on general-position perturbations. -/
def Converges (Q : ArthurCorrection A.jordan A.R A.a) : Prop :=
  (∀ f : SchwartzBruhat (rationalPoints X.G), ∀ᶠ t in 𝓝[A.directions] 1, ∀ l,
    Integrable (A.D.density X.D.ω A.C f t l) A.measure.ν) ∧
  ∀ f, ∃ z, Tendsto (correctedSum A.R A.a (A.modifiedFamily Q) (A.level f))
    (𝓝[A.directions] 1) (𝓝 z)

abbrev modifiedValue (Q : ArthurCorrection A.jordan A.R A.a) (f : X.tests.Test) : ℂ :=
  correctedLimit A.R A.a A.directions (A.modifiedFamily Q) (A.level f)

end PointPerturbation

def TwistedSingularStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} (L : SourceLevi X M),
    (∀ {p : rationalPoints M.G} (A : PointPerturbation.{w} L p)
      (Q : ArthurCorrection A.jordan A.R A.a),
      (∀ f t, correctedSum A.R A.a (A.modifiedFamily Q) (A.level f) t =
        A.sum (fun z l => leviCorrection A.R A.a l.val (A.modifiedFamily Q z)) f t) ∧
      (A.Converges Q → ∃! J : Distribution (rationalPoints X.G),
        (∀ f, J f = A.modifiedValue Q f) ∧
        ∀ b f, J ((twistedHeight X.α).compactCut b f) =
          b ((twistedHeight X.α).height (L.L.chart.j p)) * J f)) ∧
    ∀ f : X.tests.Test, ∃ Ω : Set (rationalPoints M.G), IsCompact Ω ∧
      ∀ p ∉ saturation (Conjugators (rationalTwist M.α)) Ω,
      ∀ (A : PointPerturbation.{w} L p) (Q : ArthurCorrection A.jordan A.R A.a),
        A.modifiedValue Q f = 0

end Langlands.Stabilization.Local.Twisted
