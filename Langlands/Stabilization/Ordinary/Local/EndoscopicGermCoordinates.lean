import Langlands.Stabilization.Ordinary.Local.ProperGermReindexing

/-! # The descended endoscopic germ on each geometric transfer -/

open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- Locality on raw target tests off the matching fibre, with the chosen
target top terms given by projection of the residual. -/
def TargetGermLocality {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F}
    {A : Tests.{0,0}} {I : Type} (U : GermCentre X)
    (e : I → LocalWeightedDatum X (WeilAt F)) (K : Filter (Dist A))
    (S R h : ∀ j, Dist A →ₗ[ℂ] Dist (e j).Y.tests) : Prop :=
  ∃ (P : ∀ j, StableFibres (e j).Y) (d : ∀ j, (P j).T → U.param.T),
    (∀ j, FibreGermMap U (e j) (P j) (d j)) ∧
    (∀ j, let Q := stableTests (e j).Y.s (P j).Q
          ∀ f, (∀ x, d j (Q.point x) = U.c → Q.fn f x = 0) →
            ∀ᶠ δ in K, S j δ ((e j).Y.tests.classOf f) = R j δ ((e j).Y.tests.classOf f)) ∧
    h = fun j => weightedProjection A (e j).Y.tests
      (stableTests (e j).Y.s (P j).Q).index ((d j) ⁻¹' {U.c}) (S j) (R j)

/-- The ordinary case of MW II.2.6 (2)–(7) on the fine coordinate filters.
The individual identities concern each full filter of nearby arguments. -/
def EndoscopicGermCoordinatesStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F)
    (t : LocalTriplet X) (L : SourceLevi X M) (D : GermCentre M) (U : GermCentre X)
    (P : ComparisonDomain) (Q : GermPairDomain) (H : Type) [Fintype H]
    (m : H → GermPairTerm P Q t L D) (C : ComparisonInputs t L)
    (B : C.E.Fibres) (d : ∀ i, (B i).T → D.param.T)
    (R h : ∀ i j, Dist (C.E.levi i).Y.tests →ₗ[ℂ] Dist ((C.E.ambient i).E.target j).Y.tests),
    let q := fun i => (stableTests (C.E.levi i).Y.s (B i).Q).index
    let V := fun i => (d i) ⁻¹' {D.c}
    let K := fun i => equisingularNear (C.E.levi i).Y.tests (q i) (V i)
      ((d i) ⁻¹' equisingularValues L D)
    (∀ i, FibreGermMap D (C.E.levi i) (B i) (d i)) →
    (∀ i, TargetGermLocality U (C.E.ambient i).E.entry (K i)
      (fun j => (C.stable i j).exists_extend.choose) (R i) (h i) ∧
      ReindexedProperGerms C m i (K i) (shalikaProjection (C.E.levi i).Y.tests (q i) (V i))
        (R i)) →
    let J := C.E.integral C.stable
    let g := weightedProjection M.tests X.tests U.index {U.c} J
      (J.comp D.ordinary + endoscopicMiddle m)
    let a := fun i => endoscopicWeighted (fun j => ((C.E.ambient i).E.entry j).entry)
      (matrixCenterIndex (C.E.levi i).datum) (h i)
    D.Expansion U (equisingularSupport L) J (endoscopicMiddle m) g ∧
    (∀ i, ∀ᶠ δ in K i, a i δ = g ((C.E.levi i).transfer.dualMap δ)) ∧
    ∃ W : ∀ i, Set (Dist (C.E.levi i).Y.tests), (∀ i, W i ∈ K i) ∧
      ∀ b : C.E.inputs, (∀ i, (b i).val ∈ W i) →
        ∑ i, a i (b i).val = g (C.E.transfer b)

end Langlands.Stabilization.Ordinary.Local
