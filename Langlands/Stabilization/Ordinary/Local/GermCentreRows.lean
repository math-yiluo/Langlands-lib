import Langlands.Stabilization.Ordinary.Local.GermCentreCut
import Langlands.Stabilization.Ordinary.Local.RowGermCoordinates

/-! # Ambient regular rows of the ordinary germ over a rational support set -/

open CategoryTheory Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false
universe w

namespace Langlands.Stabilization.Ordinary.Local

/-- Ambient regular rows in the clopen detect every linear condition on the
singular space over the selected Jordan fibres. In particular they recover
the singular coefficients of an orbital test. -/
def GermCentreRowsStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F) (L : SourceLevi X M)
    (D : GermCentre M) (U : OrbitCut (rationalTwist M.α)) (O : Set (rationalPoints M.G)),
    overSemisimple M.α O = overSemisimple M.α (D.param.fibre D.c) ∩ U.carrier →
    let A := M.tests
    let H := regularNear A D.index {D.c}
    let K := H ⊓ 𝓟 {i : Regular M.α | i.val ∈ U.carrier}
    let B := sourceOver M O
    let R := K ⊓ 𝓟 L.L.regular
    Detects A K L.L.regular ∧ FiniteDimensional ℂ B ∧
      ∀ g, IsGerm A H g →
        (∀ N : Submodule ℂ (Dist A), B ≤ N ↔ ∀ᶠ i in R, g (A.eval i) ∈ N) ∧
        RowDiagonalLaw.{0,0,w} A R B A.eval g ∧
        ∀ (c : Module.Dual ℂ (Dist A)) (f : A.Q),
          (∀ᶠ i in R, A.eval i f = c (g (A.eval i))) ↔ ∀ δ ∈ B, δ f = c δ

end Langlands.Stabilization.Ordinary.Local
