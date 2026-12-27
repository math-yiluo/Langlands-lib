import Langlands.Stabilization.Local.Weighted.UniformEstimate

/-! # A common exponent for the invariant perturbation formula -/

noncomputable section
open Filter Topology Classical
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open TraceFormula.Local Twisted GMFamily PerturbedRows
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w

def UniformEstimateLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} (G : PerturbationSystem.{w} L),
    G.FiniteDescent → ∃ s : ℝ, 0 < s ∧ ∀ (p : rationalPoints M.G) (f : X.tests.Test),
      let P := (G.B p).approximation (G.Q p) f
      let y := G.I.row (G.d p) (X.tests.classOf f)
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ t in G.approach p, ‖y - P t‖ ≤ c * G.r p t ^ s) ∧
      Tendsto P (G.approach p) (𝓝 y) ∧ y = limUnder (G.approach p) P

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.UniformEstimateLaws
