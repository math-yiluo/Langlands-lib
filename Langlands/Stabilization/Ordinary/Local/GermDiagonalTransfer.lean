import Langlands.Stabilization.Ordinary.Local.StableFibreGermCharts

/-! # The diagonal germ under transfer and the individual weighted sum -/

open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- Commutation with the ordinary Shalika projection as an equality of
distributions near the entire matching fibre. The two sums describe the
diagonal term before and after application of the endoscopic integral. -/
def GermDiagonalTransferStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F) (D : GermCentre M),
    (∀ (e : LocalWeightedDatum M (WeilAt F)) (P : StableFibres e.Y) (d : P.T → D.param.T),
      FibreGermMap D e P d →
      let q := (stableTests e.Y.s P.Q).index
      let V := d ⁻¹' {D.c}
      let g := shalikaProjection e.Y.tests q V
      LinearMap.range g ≤ stableGeom e.Y ∧
        ∀ᶠ δ in nearClasses e.Y.tests q V,
          e.transfer.dualMap (g δ) = D.ordinary (e.transfer.dualMap δ)) ∧
    ∀ (X : SourceSpace F) (t : LocalTriplet X) (L : SourceLevi X M)
      (C : ComparisonInputs t L) (P : C.E.Fibres) (d : ∀ i, (P i).T → D.param.T),
      (∀ i, FibreGermMap D (C.E.levi i) (P i) (d i)) →
      let q := fun i => (stableTests (C.E.levi i).Y.s (P i).Q).index
      let V := fun i => d i ⁻¹' {D.c}
      let g := fun i => shalikaProjection (C.E.levi i).Y.tests (q i) (V i)
      ∃ B, LocalGermLifts C.E D B (fun i => equisingularNear (C.E.levi i).Y.tests
        (q i) (V i) (d i ⁻¹' equisingularValues L D)) ∧
        ∀ᶠ a in B, D.ordinary (C.E.transfer a) =
            ∑ i, (C.E.levi i).transfer.dualMap (g i (a i).val) ∧
          C.E.integral C.stable (D.ordinary (C.E.transfer a)) =
            ∑ i, (C.E.ambient i).individual (C.stable i) (g i (a i).val)

end Langlands.Stabilization.Ordinary.Local
