import Langlands.Endoscopy.Global.LocalOrbital

/-! # Local domination of translates of central-character tests -/

noncomputable section
open scoped CategoryTheory.MonObj
open Filter Topology MeasureTheory Langlands.Global Langlands.Endoscopy Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology
attribute [local instance high] TwistedSpace.quotientMeasurableSpace

/-- The translates near the identity have a common majorant which is a
finite sum of norms of tests. If the original orbital integrals converge,
this gives continuity of the translated integrals on fixed quotients. -/
def OrbitalTranslateBoundStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : Place F) (H : LocalTestData v) (m : H.Measures),
    (∀ i (f : H.Test), Continuous (fun x => H.eval i x f)) →
    (∀ i (x : (H.C i).points), ∃ f : H.Test, H.eval i x f ≠ 0) →
    (∀ i (f : H.Test), ∃ S : Finset H.Test,
      ∀ᶠ z in 𝓝 (1 : (H.C i).points), ∀ x,
        ‖H.eval i (z * x) f‖ ≤ ∑ g ∈ S, ‖H.eval i x g‖) ∧
    (m.Converges → ∀ i (a : H.Reg i) (f : H.Test),
      ContinuousAt (fun z => ∫ q, (H.ordinary i).orbitFunction a.val
        (fun y => H.eval i (z * y) f) q ∂m.quotient i a) 1)

end Langlands.Stabilization.Ordinary.Local
