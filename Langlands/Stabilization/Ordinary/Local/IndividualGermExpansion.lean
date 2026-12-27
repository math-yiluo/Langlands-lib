import Langlands.Stabilization.Ordinary.Local.IntermediateGermCancellation
import Langlands.Stabilization.Local.Weighted.LeviRegrouping

/-! # The endoscopic germ at one Levi datum -/

open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Classical

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {D : GermCentre M}
  {P : ComparisonDomain} {Q : GermPairDomain} {H : Type} [Fintype H]

/-- Expansions in the stable target quotients and localization of their
matching rows at the ambient centre. -/
def TargetGermCharts {B : Tests.{0,0}} {ι : Type} (U : GermCentre X)
    (E : ι → LocalWeightedDatum X (WeilAt F)) (K : Filter (Dist B))
    (S R g : ∀ j, Dist B →ₗ[ℂ] Dist (E j).Y.tests) : Prop :=
  ∀ j, ∃ (Z : Type) (_ : TopologicalSpace Z) (q : (E j).Y.tests.Index → Z) (V : Set Z),
    V.Finite ∧ RowsNear (E j).pair.rows (regularNear X.tests U.index {U.c})
      (regularNear (E j).Y.tests q V) ∧
    Detects (E j).Y.tests (regularNear (E j).Y.tests q V) (E j).pair.rows.regular ∧
    WeightedExpansion B (E j).Y.tests K q V (S j) (R j) (g j)

/-- The lifted ambient parameters give the upper endoscopic integral on
each elliptic fibre. The lower weighted sum recovers the specified input. -/
def FibreGermValue {T : Type} [Fintype T] {V : Option H → Type} [∀ l, Fintype (V l)]
    (π : LeviProjection (Option H) T V) (n : ℕ) (Y : T → Option H → Dist X.tests)
    (l : Option H) (C : ComparisonInputs t L) (z : Dist M.tests) : Prop :=
  ∃ u : V l → Dist M.tests,
    (∀ v, π.leviElliptic l v → u v ∈ sourceGeom M ∧
      π.fiber Y l v = C.E.integral C.stable (u v)) ∧ π.lower n l u = z

/-- Data for regrouping the proper stable terms by their images in the
Levi parameter spaces, with the source as the distinguished index. -/
def ProperGermFibres (C : ComparisonInputs t L) (m : H → GermPairTerm P Q t L D)
    (i : C.E.Idx) (K : Filter (Dist (C.E.levi i).Y.tests))
    (R : ∀ j, Dist (C.E.levi i).Y.tests →ₗ[ℂ] Dist ((C.E.ambient i).E.target j).Y.tests) : Prop :=
  let A := (C.E.ambient i).E
  let n := matrixCenterIndex (C.E.levi i).datum
  ∃ (V : Option H → Type) (_ : ∀ l, Fintype (V l)) (π : LeviProjection (Option H) A.K V),
    (∀ j, π.ambientElliptic j ∧ π.ambientIndex j = matrixCenterIndex (A.entry j).datum) ∧
    (∀ l v, π.leviElliptic l v → π.leviIndex l v ≠ 0) ∧
    ∀ᶠ δ in K, ∃ Y : A.K → Option H → Dist X.tests,
      (∀ j, (A.entry j).transfer.dualMap (R j δ) =
        ∑ l, if π.leviElliptic l (π.project l j) then Y j l else 0) ∧
      let x := (C.E.levi i).transfer.dualMap δ
      FibreGermValue π n Y none C (D.ordinary x) ∧
      ∀ l, FibreGermValue π n Y (some l) (m l).rows ((m l).gE x)

end

/-- Transfer the stable top germs with the full Levi centre index and
regroup the proper terms for one elliptic source datum. -/
def IndividualGermExpansionStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F)
    (t : LocalTriplet X) (L : SourceLevi X M) (D : GermCentre M) (U : GermCentre X)
    (P : ComparisonDomain) (Q : GermPairDomain) (H : Type) [Fintype H]
    (m : H → GermPairTerm P Q t L D) (C : ComparisonInputs t L) (i : C.E.Idx)
    (K : Filter (Dist (C.E.levi i).Y.tests))
    (R h : ∀ j, Dist (C.E.levi i).Y.tests →ₗ[ℂ] Dist ((C.E.ambient i).E.target j).Y.tests),
    let A := C.E.ambient i
    let J := C.E.integral C.stable
    let τ := (C.E.levi i).transfer.dualMap
    let g := endoscopicWeighted (fun j => (A.E.entry j).entry)
      (matrixCenterIndex (C.E.levi i).datum) h
    TargetGermCharts U A.E.entry K (fun j => (C.stable i j).exists_extend.choose) R h →
    ProperGermFibres C m i K R →
    WeightedExpansion (C.E.levi i).Y.tests X.tests K U.index {U.c}
      (A.individual (C.stable i)) ((J.comp D.ordinary + endoscopicMiddle m).comp τ) g

end Langlands.Stabilization.Ordinary.Local
