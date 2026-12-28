import Langlands.Stabilization.Local.Weighted.InductionTest

/-! # The common test for descent of an induced distribution -/

noncomputable section
open Classical Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted HarmonicAnalysis
open Endoscopy.Weighted.LogGerm (Torus)
open Hecke.TestFunction (leftTranslate)
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

/-- Central translation commutes with the normalized constant term. The
ordinary comparisons of MW II.1.7 yield one test on the inducing Levi. -/
def InductionTestLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F],
  (∀ {M R : SourceSpace F} (U : SourceLevi M R) (b : rationalPoints R.G),
    (∀ y, y * U.L.chart.i b = U.L.chart.i b * y) →
    ∀ (f : SchwartzBruhat (rationalPoints M.G)) (g : SchwartzBruhat (rationalPoints R.G)),
      (∀ y, g y = U.L.chart.constant M.D.ω f y) →
      ∀ y, leftTranslate b⁻¹ g y = U.L.chart.constant M.D.ω (leftTranslate (U.L.chart.i b)⁻¹ f) y) ∧
  ∀ {Λ : Type} [SemilatticeInf Λ] [OrderTop Λ] [OrderBot Λ] [Fintype Λ]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Y : Λ → SourceSpace F} {m : Λ} (D : InductionInterval.{w,v} Y m E)
    (p : rationalPoints (Y ⊤).G) {I : Type} (q : I → rationalPoints (Y m).G)
    (z : D.Param p) (t : ∀ i, Torus F (D.S.A (q i)).T)
    (e : ∀ i, {r : Λ // r ≤ m} ≃ D.S.indices (q i))
    (r : {r : Λ // r ≤ m}) (x : (Y ⊥).tests.Q), D.OrdinaryComparison p q z t e r x →
    ∃ y : (Y m).tests.Q, (∀ᶠ a in 𝓝[((D.G ⊥).A p).directions] z,
        D.level p ⊥ r.val x a = ((D.G ⊥).d p).val (D.c y)) ∧
      ∀ i, ((D.S.B (q i)).ambient (e i r)).row
        ((D.S.B (q i)).translated (e i r) (t i)) x = (D.S.d (q i)).val y

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.InductionInterval.OrdinaryComparison
#check Langlands.Stabilization.Local.Weighted.InductionTestLaws
