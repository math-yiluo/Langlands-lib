import Langlands.Stabilization.Ordinary.Local.RegularEquisingular

/-! # Stable orbital rows on the equisingular domain -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- All summands of a stable row have the same parameter and common regularity.
The stable rows approach the stable equisingular domain and admit parameter cutoffs. -/
def StableRegularEquisingularStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F) (L : SourceLevi X M)
    (D : GermCentre M) (S : StableSource M),
    let A := M.tests
    let s := sourceRows M S
    let r := stableRow A s
    let K := regularNear A D.index {D.c}
    (∀ i, ∀ j ∈ (s i).support, D.index j = D.index i ∧ (i ∈ L.L.regular → j ∈ L.L.regular)) ∧
    StableCutoffs A s D.index {D.c} ∧
    (∀ i ∈ L.L.regular, r i ∈ regularGeom L ⊓ stableDual A s) ∧
    Tendsto r (K ⊓ 𝓟 L.L.regular) (D.near (stableEquisingularSupport L S)) ∧
    ∀ g, IsGerm A K g → ∀ f : A.Q, ∀ᶠ i in K, g (r i) f = r i f

end Langlands.Stabilization.Ordinary.Local
