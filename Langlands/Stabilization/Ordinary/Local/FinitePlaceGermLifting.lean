import Langlands.Endoscopy.Global.LocalOrbital
import Langlands.Endoscopy.Weighted.ShiftTransport

/-! # Simultaneous lifting of local test germs in the kernel of transfers -/

noncomputable section
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false

universe s l

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

/-- At a finite place, prescribe one test germ at each of finitely many
invariants. They can be realized simultaneously by one central-character
function in the common kernel exactly when each image vanishes locally. -/
def FinitePlaceGermLiftingStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : FinitePlace F)
    (H : LocalTestData (Sum.inr v : Place F)) (M : H.Measures) (hc : M.Converges)
    (Y : Type s) [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [TotallyDisconnectedSpace Y] (π : ∀ i, (H.C i).points → Y),
    (∀ i, Continuous (π i)) →
    (∀ i z x, π i (H.embed i z * x) = π i x) →
    (∀ i (x y : (H.C i).points), π i (y⁻¹ * x * y) = π i x) →
    let A := M.tests hc
    let p : H.Index → Y := fun k => π k.1 k.2.val
    ∀ (L : Type l) [Finite L] (B : L → Tests.{0,0}) (q : ∀ j, (B j).Index → Y)
      (T : ∀ j, A.Q →ₗ[ℂ] (B j).Q) (m : ∀ j, Matching A (B j)) (S : Finset Y),
      (∀ j, (m j).IsTransfer (T j) ∧ (m j).Determines ∧
        MatchedInvariants (m j) p (q j) id ∧
        ∀ c ∈ S, Detects (B j) (classFilter (q j) c) (m j).regular) →
      ∀ f : Y → A.Q,
        (∀ c ∈ S, ∀ j, T j (f c) ∈ vanishing (B j) (classFilter (q j) c)) ↔
        ∃ g : H.Test, (∀ j, T j (A.classOf g) = 0) ∧
          ∀ c ∈ S, A.classOf g - f c ∈ vanishing A (classFilter p c)

end Langlands.Stabilization.Ordinary.Local
