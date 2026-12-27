import Langlands.Stabilization.Ordinary.Local.IndividualGermExpansion

/-! # The endoscopic expansion on the original Levi -/

open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- Nearby geometric inputs lift to nearby tuples of stable geometric distributions. -/
def LocalGermLifts {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} {L : SourceLevi X M}
    (E : LeviTransfers L) (D : GermCentre M) (B : Filter E.inputs)
    (K : ∀ i, Filter (Dist (E.levi i).Y.tests)) : Prop :=
  D.near (equisingularSupport L) ≤ map E.transfer B ∧
    ∀ i, Tendsto (fun d : E.inputs => (d i).val) B (K i)

/-- Endoscopic expansion and independence of the sum of individual top
terms from the decomposition, as a germ of distributions. -/
def EndoscopicGermExpansionStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F)
    (t : LocalTriplet X) (L : SourceLevi X M) (D : GermCentre M) (U : GermCentre X)
    (P : ComparisonDomain) (Q : GermPairDomain) (H : Type) [Fintype H]
    (m : H → GermPairTerm P Q t L D) (C : ComparisonInputs t L)
    (B : Filter C.E.inputs) (K : ∀ i, Filter (Dist (C.E.levi i).Y.tests))
    (R h : ∀ i j, Dist (C.E.levi i).Y.tests →ₗ[ℂ] Dist ((C.E.ambient i).E.target j).Y.tests),
    LocalGermLifts C.E D B K →
    (∀ i, TargetGermCharts U (C.E.ambient i).E.entry (K i)
      (fun j => (C.stable i j).exists_extend.choose) (R i) (h i) ∧
      ProperGermFibres C m i (K i) (R i)) →
    let J := C.E.integral C.stable
    let g := weightedProjection M.tests X.tests U.index {U.c} J
      (J.comp D.ordinary + endoscopicMiddle m)
    let value := fun d : C.E.inputs => ∑ i,
      endoscopicWeighted (fun j => ((C.E.ambient i).E.entry j).entry)
        (matrixCenterIndex (C.E.levi i).datum) (h i) (d i).val
    D.Expansion U (equisingularSupport L) J (endoscopicMiddle m) g ∧
    (∀ᶠ d in B, value d = g (C.E.transfer d)) ∧
    (∃ S ∈ B, ∀ d ∈ S, ∀ d' ∈ S, C.E.transfer d = C.E.transfer d' → value d = value d') ∧
    ∀ g', D.Expansion U (equisingularSupport L) J (endoscopicMiddle m) g' →
      g' =ᶠ[D.near (equisingularSupport L)] g

end Langlands.Stabilization.Ordinary.Local
