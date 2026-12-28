import Langlands.Stabilization.Ordinary.Local.StableCentralizerSlice

/-! # Stable descent on nearby geometric distributions -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- Support control, local uniqueness and compatibility with Shalika
projection for stable descent in invariant test coordinates. -/
def StableSliceTransportStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M R : SourceSpace F}
    {D : GermCentre M} {A : GermCentre R} {m : StableSource M} {r : StableSource R}
    (T : StableCentralizerSlice D A m r) (c : M.tests.Q →ₗ[ℂ] R.tests.Q), T.Realizes c →
    let H := stableDual R.tests (sourceRows R r)
    let K := stableDual M.tests (sourceRows M m)
    (∃ U ∈ 𝓝 A.c, ∀ V ⊆ U, ∀ δ ∈ supportedOn R.tests A.index V ⊓ H,
      c.dualMap δ ∈ supportedOn M.tests D.index (T.S.parameter '' V) ⊓ K ∧
      ∀ c', T.Realizes c' → c.dualMap δ = c'.dualMap δ) ∧
    Tendsto c.dualMap (A.near H) (D.near K) ∧
    ∀ᶠ δ in A.near H, c.dualMap (A.ordinary δ) = D.ordinary (c.dualMap δ)

end Langlands.Stabilization.Ordinary.Local
