import Langlands.Endoscopy.Global.LocalOrbital

/-! # Detecting support of a stable unit orbital integral -/

open CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

/-- For trivial central subgroup, positivity of the real part of a stable
unit orbital integral detects intersection with the level. -/
def StableUnitPositivityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : FinitePlace F)
    (H : LocalTestData (Sum.inr v : Place F)) [Subsingleton H.Z],
    H.OpenLevel → ∀ (m : H.Measures) (h : m.Converges)
      (i : H.I) (t : H.Reg i) (R : H.Representatives i t)
      (f : H.Test), H.IsUnitTest f →
    (0 < (m.stable h R f).re ↔ ∃ y ∈ H.K i,
      geometricConjugate (Iso.refl (H.C i).G) t.val y)

end Langlands.Stabilization.Ordinary.Local
