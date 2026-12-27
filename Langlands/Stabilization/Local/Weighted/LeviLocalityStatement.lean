import Langlands.Stabilization.Local.Weighted.LeviSlices
import Langlands.Stabilization.Local.Weighted.NestedHeights
import Langlands.TraceFormula.Local.EquisingularSupportStatement

/-! # Local test representation and the invariant quotient recursion -/

noncomputable section
open Classical MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open TraceFormula.Local HarmonicAnalysis QuotientIntegration Twisted PerturbedRows
open Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace twistedPointTotallyDisconnected

universe w

/-- The proper terms at the nearby points can be evaluated on fixed
compact representatives. The output map acts on the invariant quotient. -/
def LeviLocalityLaws : Prop :=
  EquisingularSupportStatement.{0,w,w} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {p : rationalPoints M.G} (A : PointPerturbation.{w} L p)
    (C : PointCentralizer X.α (A.D.A.point p)), A.D.A.EquisingularAt C →
    ∀ (I : InvariantInputs L) (d : rationalPoints M.G → sourceGeom M)
      (ν : Measure (LeftQuotient (leviImage L))) (c : rationalPoints X.G → ℂ)
      (U : ∀ k, InvariantInputs (I.levis k).lower),
    (∀ᶠ y in 𝓝 p, Carried (M := M) (d y) (pointOrbit M y)) →
    (∀ f : SchwartzBruhat (rationalPoints X.G), ∀ᶠ y in 𝓝 p,
      ∃ v : LeftQuotient (leviImage L) → ℂ, Integrable v ν ∧
        (∀ g, v (leftQuotientMap (leviImage L) g) =
          c g * (d y).val (M.tests.classOf (conjugateLeviTest L g f))) ∧
        I.J (d y) f = ∫ q, v q ∂ν) →
    (∀ k, ExtendsWeighted (sourceChart (I.levis k).Y) (U k).row (I.lower k)) →
    (∀ k, ∀ᶠ y in 𝓝 p, PointHeight (U k) (d y) y) →
    (∀ k (x : (I.levis k).Y.tests.Q), ∃ h : M.tests.Q, ∀ᶠ y in 𝓝 p,
      (U k).row (d y) x = (d y).val h) →
    ∃ T : X.tests.Q →ₗ[ℂ] M.tests.Q, ∀ x, ∃ N ∈ 𝓝 p,
      ∀ δ ∈ Submodule.span ℂ ((fun y => (d y).val) '' N), I.integral δ x = δ (T x)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.LeviLocalityLaws
