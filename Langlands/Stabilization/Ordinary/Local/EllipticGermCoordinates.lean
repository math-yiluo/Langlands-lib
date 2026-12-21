import Langlands.Endoscopy.Weighted.OrbitalSupport

/-! # Separation of local germ coefficients by cuspidal tests -/

noncomputable section
open Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false

universe u v s l w x

namespace Langlands.Stabilization.Ordinary.Local

/-- If the local images of the transposes span the designated part of the
basis, tests in the common kernel take arbitrary values on the complementary
part. Equality of germs there detects precisely the complementary coefficients. -/
def EllipticGermCoordinatesStatement : Prop :=
  ∀ (A : Tests.{u,v}) (Y : Type s) [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] (p : A.Index → Y)
    (_P : OrbitalSpace A p) (c : Y) (L : Type l) [Finite L]
    (B : L → Tests.{u,v}) (q : ∀ j, (B j).Index → Y) (C : ∀ j, A.Q →ₗ[ℂ] (B j).Q)
    (m : ∀ j, Matching A (B j)), (∀ j, (m j).IsTransfer (C j) ∧ (m j).Determines ∧
      Detects (B j) (classFilter (q j) c) (m j).regular ∧
      ∀ k : (m j).regular, ∀ i ∈ ((m j).coeff k).support, p i = q j k.val) →
    let N := ⨅ j, LinearMap.ker (C j)
    let D := geometricAt A (classFilter p c)
    ∀ (J : Type w) [Fintype J] (b : Module.Basis J ℂ D) (allowed : Set J),
    (⨆ j, (geometricAt (B j) (classFilter (q j) c)).map (C j).dualMap) =
      Submodule.span ℂ ((fun r => (b r).val) '' allowed) →
    (∀ u : J → ℂ, (∀ r ∈ allowed, u r = 0) →
      ∃ f : A.Q, f ∈ N ∧ ∀ r, (b r).val f = u r) ∧
    (∀ (X : Type x) (E : Filter X) (g h : X → D),
      (∀ f ∈ N, ∀ᶠ a in E, (g a).val f = (h a).val f) ↔
      ∀ r ∉ allowed, ∀ᶠ a in E, b.repr (g a) r = b.repr (h a) r)

end Langlands.Stabilization.Ordinary.Local
