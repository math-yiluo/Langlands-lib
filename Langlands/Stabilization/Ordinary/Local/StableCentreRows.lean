import Langlands.Stabilization.Local.Weighted.GermConsequences
import Langlands.Stabilization.Ordinary.Local.RowGermCoordinates

/-! # Stable regular rows detect the stable dual at a germ centre -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false
universe w

namespace Langlands.Stabilization.Ordinary.Local

/-- The ambient regular stable rows projected by any ordinary germ at the
centre detect all linear conditions on the stable singular space. -/
def StableCentreRowsStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F) (L : SourceLevi X M)
    (D : GermCentre M) (S : StableSource M),
    let A := M.tests
    let H := regularNear A D.index {D.c}
    let R := H ⊓ 𝓟 L.L.regular
    let r := stableRow A (sourceRows M S)
    let B := stableSourceOver M S (D.param.fibre D.c)
    IsGerm A H D.ordinary ∧ FiniteDimensional ℂ B ∧
      ∀ g, IsGerm A H g →
        (∀ N : Submodule ℂ (Dist A), B ≤ N ↔ ∀ᶠ i in R, g (r i) ∈ N) ∧
        RowDiagonalLaw.{0,0,w} A R B r g ∧
        ∀ (c : Module.Dual ℂ (Dist A)) (f : A.Q),
          (∀ᶠ i in R, r i f = c (g (r i))) ↔ ∀ δ ∈ B, δ f = c δ

end Langlands.Stabilization.Ordinary.Local
