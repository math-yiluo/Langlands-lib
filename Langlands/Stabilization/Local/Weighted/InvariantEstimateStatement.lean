import Langlands.Stabilization.Local.Weighted.InvariantEstimate

/-! # The limit and power estimate in the invariant recursion -/

noncomputable section
open Filter Topology Classical
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer TraceFormula.Local
open GMFamily HarmonicAnalysis Twisted
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w

/-- Inductive passage from the noninvariant estimate and the compact
proper-Levi estimates to II.1.7(2)–(3) at the same exponent. -/
def InvariantEstimateLaws : Prop :=
  ∀ (s : ℝ), 0 < s → ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {p : rationalPoints M.G} (A : PointPerturbation.{w} L p)
    (Q : ArthurCorrection A.jordan A.R A.a) (I : InvariantInputs L) (B : PerturbedRows A I)
    (d : sourceGeom M) (r : Torus F A.T → ℝ),
    let u := 𝓝[A.directions] (1 : Torus F A.T)
    let J := correctedSum A.R A.a (A.modifiedFamily Q)
    Carried (M := M) d (pointOrbit M p) → (∀ f, I.J d f = A.modifiedValue Q f) →
    B.Compatible d → Tendsto r u (𝓝 0) →
    (∀ f, ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in u, ‖A.modifiedValue Q f - J (A.level f) t‖ ≤ c * r t ^ s) →
    (∀ k x, ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in u,
      ‖(B.base k).row d x - B.proper Q k x t‖ ≤ c * r t ^ s) →
    ∀ f : X.tests.Test,
      (∀ᶠ t in u, B.approximation Q f t = J (A.level f) t -
        ∑ k, B.proper Q k (PerturbedRows.slice I p k f) t) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ t in u,
        ‖I.row d (X.tests.classOf f) - B.approximation Q f t‖ ≤ c * r t ^ s) ∧
      Tendsto (B.approximation Q f) u (𝓝 (I.row d (X.tests.classOf f)))

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.InvariantEstimateLaws
