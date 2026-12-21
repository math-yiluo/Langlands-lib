import Langlands.Endoscopy.Weighted.OrbitalSupport

/-! # Restricting an orbital basis to a rational semisimple class -/

noncomputable section
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Ordinary.Local

universe u v s w

/-- In a finite orbital basis adapted to classes, the local dual at `c` has the
subbasis labelled by `c`. Its coordinates are the original ones restricted to that
subfamily, and all the omitted coordinates of local distributions are zero. -/
def RationalGermSupportStatement : Prop :=
  ∀ (A : Tests.{u,v}) (Y : Type s) [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] (p : A.Index → Y)
    (_P : OrbitalSpace A p) (c : Y) (U : Submodule ℂ (Dist A))
    (J : Type w) [Fintype J] (b : Module.Basis J ℂ U) (part : J → Y),
    (∀ j, (b j).val ∈ geometricAt A (classFilter p (part j))) →
    geometricAt A (classFilter p c) ≤ U →
    let D := geometricAt A (classFilter p c)
    (∀ τ : U, τ.val ∈ D → ∀ j, part j ≠ c → b.repr τ j = 0) ∧
    ∃ a : Module.Basis {j // part j = c} ℂ D,
      (∀ j, (a j).val = (b j.val).val) ∧
      ∀ (τ : U) (h : τ.val ∈ D) j, a.repr ⟨τ.val, h⟩ j = b.repr τ j.val

end Langlands.Stabilization.Ordinary.Local
