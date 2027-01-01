import Langlands.Stabilization.Local.Weighted.CoverProjectionStatement

/-! # Compact tests for comparison of germs under a central covering -/

noncomputable section
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis CentralCoverChart
open Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

/-- A simultaneous lift for all conjugate evaluations and finite separation on a
space of distributions supported in the target neighborhood. -/
def CoverEvaluationLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G S : SourceSpace F} (C : CentralCoverChart G S),
    (∀ (T : C.Passage) (f : coverTests C.downstairs), ∃ φ : coverTests C.upstairs,
      (∀ u, ∀ y ∈ C.upstairs, (T.act u φ).val y = f.val (u⁻¹ * C.proj y * u)) ∧
      ∀ U, C.Representatives U → ∀ δ,
        (T.forward δ).val (G.tests.classOf f.val) = (U.card : ℂ)⁻¹ *
          ∑ u ∈ U, (G.D.ω u : ℂ) * δ.val (S.tests.classOf (T.act u φ).val)) ∧
    (HasCuts G C.downstairs → ∀ (W : Submodule ℂ (Dist G.tests)) [FiniteDimensional ℂ W],
      W ≤ geomIn G C.downstairs → ∃ B : Finset (coverTests C.downstairs),
        ∀ a b : W, (∀ f ∈ B, a.val (G.tests.classOf f.val) = b.val (G.tests.classOf f.val)) → a = b)

#check Langlands.Stabilization.Local.Weighted.CoverEvaluationLaws
end Langlands.Stabilization.Local.Weighted
