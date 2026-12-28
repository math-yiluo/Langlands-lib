import Langlands.Stabilization.Local.Weighted.MeasuredSystem

/-! # The uniform estimate with a system of functions in measured charts -/

noncomputable section
open Classical Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted
open GMFamily Endoscopy.Weighted Endoscopy.Weighted.LogGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

/-- The induced inputs are geometric. The measured comparison functional
gives the limit in II.1.9(4) with one exponent for all source points and tests. -/
def MeasuredSystemLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Λ : Type} [SemilatticeInf Λ]
    [OrderTop Λ] [OrderBot Λ] [Fintype Λ] {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : Λ → SourceSpace F}
    (H : SystemIntervals.{w,v} Y E), H.Compatible →
    (∀ (p : rationalPoints (Y ⊤).G) (m : Λ),
      (H.D m).c.dualMap (H.g.d p).val ∈ sourceGeom (Y m)) ∧
    ∃ s : ℝ, 0 < s ∧ ∀ (p : rationalPoints (Y ⊤).G) (x : (Y ⊥).tests.Q),
      let r := twistedCorrectionB H.a F (H.T p) (H.ρ p) (H.χ p)
      let f := correctedSum H.R H.a r (H.levels p x)
      let y := H.comparison p x
      Tendsto f (H.g.approach p) (𝓝 y) ∧
      correctedLimit H.R H.a (H.g.A p).directions r (H.levels p x) = y ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in H.g.approach p, ‖y - f t‖ ≤ C * H.g.r p t ^ s

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.SystemIntervals.Compatible
#check Langlands.Stabilization.Local.Weighted.MeasuredSystemLaws
