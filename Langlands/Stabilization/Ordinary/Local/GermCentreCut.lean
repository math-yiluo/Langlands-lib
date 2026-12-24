import Langlands.Stabilization.Local.Weighted.GermConsequences

/-! # Restricting the diagonal germ in a stable fibre by an invariant clopen -/

open CategoryTheory Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- A clopen union of rational orbits selecting the prescribed Jordan fibres
cuts out the geometric dual of the restricted regular filter. The projected
diagonal germ agrees there with the original germ on all nearby rows. -/
def GermCentreCutStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F) (D : GermCentre M)
    (U : OrbitCut (rationalTwist M.α)) (O : Set (rationalPoints M.G)),
    overSemisimple M.α O = overSemisimple M.α (D.param.fibre D.c) ∩ U.carrier →
    let L := regularNear M.tests D.index {D.c}
    let K := L ⊓ 𝓟 {i : Regular M.α | i.val ∈ U.carrier}
    let P := (U.project M.d).dualMap
    D.distributions = geometricAt M.tests L ∧
    sourceOver M O = geometricAt M.tests K ∧
    sourceOver M O = D.distributions.map P ∧
    (∀ R, Detects M.tests L R → Detects M.tests K R) ∧
    IsGerm M.tests L D.ordinary ∧
    ∀ g, IsGerm M.tests L g → IsGerm M.tests K (P.comp g) ∧
      ∀ᶠ i in K, P (g (M.tests.eval i)) = g (M.tests.eval i) ∧
        g (M.tests.eval i) ∈ sourceOver M O

end Langlands.Stabilization.Ordinary.Local
