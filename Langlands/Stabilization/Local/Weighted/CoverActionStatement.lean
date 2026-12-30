import Langlands.Stabilization.Local.Weighted.CoverTestsStatement

/-! # Conjugation on tests in a central covering chart -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy.SimultaneousTransfer HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj

namespace CentralCoverChart

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G S : SourceSpace F} (C : CentralCoverChart G S)

/-- The lift of `x ↦ u⁻¹ x u` on the star neighborhood, fixed off that set. -/
def move (u : rationalPoints G.G) (x : rationalPoints S.G) : rationalPoints S.G :=
  if hx : x ∈ C.upstairs then (C.lifted u x hx).choose else x

end CentralCoverChart

/-- Lifted conjugation acts on compact star tests. On the target the
weighted conjugation preserves every orbital class. -/
def CoverActionLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G S : SourceSpace F} (C : CentralCoverChart G S),
    (∀ u, ContinuousOn (C.move u) C.upstairs ∧
      ∀ x ∈ C.upstairs, C.move u x ∈ C.upstairs ∧ C.proj (C.move u x) = u⁻¹ * C.proj x * u) ∧
    (∀ x, C.move 1 x = x) ∧ (∀ u v x, C.move (u * v) x = C.move v (C.move u x)) ∧
    (∃! L : rationalPoints G.G →* Module.End ℂ (coverTests C.upstairs),
      ∀ u φ x, (L u φ).val x = φ.val (C.move u x)) ∧
    (∀ u (f : coverTests C.downstairs), ∃! k : coverTests C.downstairs,
      (∀ y, k.val y = f.val (u⁻¹ * y * u)) ∧
      (G.D.ω u : ℂ) • G.tests.classOf k.val = G.tests.classOf f.val)

#check Langlands.Stabilization.Local.Weighted.CoverActionLaws

end Langlands.Stabilization.Local.Weighted
