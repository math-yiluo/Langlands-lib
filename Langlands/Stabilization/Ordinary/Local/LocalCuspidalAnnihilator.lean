import Langlands.Endoscopy.Weighted.OrbitalSupport

/-! # Localization of the common kernel of constant terms and transfer -/

noncomputable section
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false

universe u v s l

namespace Langlands.Stabilization.Ordinary.Local

/-- The rows of each map preserve the ambient semisimple invariant, and
its regular target evaluations determine both the quotient and its germ. -/
def ClassMatching {Y : Type s} [TopologicalSpace Y] {A : Tests.{u,v}}
    {L : Type l} {B : L → Tests.{u,v}} (p : A.Index → Y)
    (q : ∀ j, (B j).Index → Y) (c : Y) (C : ∀ j, A.Q →ₗ[ℂ] (B j).Q) : Prop :=
  ∀ j, ∃ m : Matching A (B j), m.IsTransfer (C j) ∧ m.Determines ∧
    Detects (B j) (classFilter (q j) c) m.regular ∧
    ∀ k : m.regular, ∀ i ∈ (m.coeff k).support, p i = q j k.val

/-- At one class the common kernel surjects onto the common kernel of
the local maps. Dually, its local annihilator is the sum of local images
under the transpose maps. The family may include stable projection. -/
def LocalCuspidalAnnihilatorStatement : Prop :=
  ∀ (A : Tests.{u,v}) (Y : Type s) [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] (p : A.Index → Y)
    (_P : OrbitalSpace A p) (c : Y) (L : Type l) [Finite L]
    (B : L → Tests.{u,v}) (q : ∀ j, (B j).Index → Y) (C : ∀ j, A.Q →ₗ[ℂ] (B j).Q),
    ClassMatching p q c C →
    let N := ⨅ j, LinearMap.ker (C j)
    (vanishing A (classFilter p c) ⊔ N =
      ⨅ j, (vanishing (B j) (classFilter (q j) c)).comap (C j)) ∧
    (geometricAt A (classFilter p c) ⊓ N.dualAnnihilator =
      ⨆ j, (geometricAt (B j) (classFilter (q j) c)).map (C j).dualMap)

end Langlands.Stabilization.Ordinary.Local
