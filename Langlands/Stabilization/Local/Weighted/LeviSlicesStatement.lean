import Langlands.Stabilization.Local.Weighted.LeviSlices
import Langlands.TraceFormula.Local.EquisingularSupportStatement

/-! # Representing a quotient integral near an equisingular point by one Levi test -/

noncomputable section
open Classical MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open TraceFormula.Local HarmonicAnalysis QuotientIntegration Twisted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace twistedPointTotallyDisconnected

universe w

def LeviSlicesLaws : Prop :=
  EquisingularSupportStatement.{0,w,w} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {p : rationalPoints M.G} (A : PointPerturbation.{w} L p)
    (C : PointCentralizer X.α (A.D.A.point p)), A.D.A.EquisingularAt C →
    ∀ f : SchwartzBruhat (rationalPoints X.G),
    let R := fun g => conjugateLeviTest L g f
    (∀ g y, R g y = f ((rationalTwist X.α).conj g (L.L.chart.j y))) ∧
    IsLocallyConstant R ∧
    ∃ K : Set (rationalPoints X.G), IsCompact K ∧ (R '' K).Finite ∧
      (∀ᶠ y in 𝓝 p, ∀ g, leftQuotientMap (leviImage L) g ∉ leftQuotientMap (leviImage L) '' K →
        ∀ z ∈ pointOrbit M y, R g z = 0) ∧
      ∀ (d : rationalPoints M.G → sourceGeom M) (ν : Measure (LeftQuotient (leviImage L)))
        (c : rationalPoints X.G → ℂ) (V : rationalPoints M.G → LeftQuotient (leviImage L) → ℂ),
        (∀ᶠ y in 𝓝 p, Carried (M := M) (d y) (pointOrbit M y) ∧ Integrable (V y) ν ∧
          ∀ g, V y (leftQuotientMap (leviImage L) g) = c g * (d y).val (M.tests.classOf (R g))) →
        ∃ h ∈ Submodule.span ℂ (R '' K), ∀ᶠ y in 𝓝 p,
          (∫ q, V y q ∂ν) = (d y).val (M.tests.classOf h)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.LeviSlicesLaws
