import Langlands.Stabilization.Local.Weighted.CoverProjectionStatement

/-! # Decomposition into central translates for the covering chart -/

noncomputable section
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy.SimultaneousTransfer HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

open CentralCoverChart

/-- MW III.3.1, central summands of the target and their images under the reverse transpose. -/
def CoverCenterLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S : SourceSpace F}
    (C : CentralCoverChart G S), C.RegularPassage → (∃ U, C.Representatives U) →
    HasCuts G C.downstairs → HasCuts S C.upstairs →
    ∃ (J : C.Z → geomIn G (C.proj '' C.upstairs) →ₗ[ℂ] geomIn G C.downstairs)
      (e : (C.Z →₀ geomIn G (C.proj '' C.upstairs)) ≃ₗ[ℂ] geomIn G C.downstairs),
      (∀ z b (f k : SchwartzBruhat (rationalPoints G.G)), (∀ y, k y = f (z.val * y)) →
        (J z b).val (G.tests.classOf f) = b.val (G.tests.classOf k)) ∧
      (∀ a, e a = a.sum fun z b => J z b) ∧
      ∀ T : C.Passage, (∀ z b, T.reverse (J z b) = T.reverse (C.includeImage b)) ∧
        ∀ δ, T.reverse δ = (e.symm δ).sum fun _ b => T.reverse (C.includeImage b)

#check Langlands.Stabilization.Local.Weighted.CoverCenterLaws

end Langlands.Stabilization.Local.Weighted
