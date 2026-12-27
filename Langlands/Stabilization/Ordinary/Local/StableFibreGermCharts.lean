import Langlands.Stabilization.Ordinary.Local.LeviGermLifting
import Langlands.Stabilization.Local.Weighted.TransferFibres

/-! # Stable semisimple fibres in the Levi and ambient germ filters -/

open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- A finite-to-one closed continuous map of semisimple parameters agreeing
on the norm locus, with determining regular rows. -/
def FibreGermMap {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F} (D : GermCentre M)
    (e : LocalWeightedDatum M (WeilAt F)) (P : StableFibres e.Y) (d : P.T → D.param.T) : Prop :=
  e.pair.rows.Determines ∧ Continuous d ∧ IsClosedMap d ∧ (∀ c, (d ⁻¹' {c}).Finite) ∧
    ∀ (j : e.pair.N.rows e.Y.E) (x : Regular M.α), x.val ∈ e.pair.N.locus e.Y.E j.val →
      D.param.P.value x.val = d (P.Q.value (e.Y.E.project j.val.val))

/-- Local lifting on the full inverse images of the centre and permitted
values, and construction of the ambient charts from locality on raw tests. -/
def StableFibreGermChartsStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F) (D : GermCentre M),
    (∀ (X : SourceSpace F) (L : SourceLevi X M) (E : LeviTransfers L) (P : E.Fibres)
      (d : ∀ i, (P i).T → D.param.T),
      (∀ i, FibreGermMap D (E.levi i) (P i) (d i)) →
      ∃ B, LocalGermLifts E D B (fun i => equisingularNear (E.levi i).Y.tests
        (stableTests (E.levi i).Y.s (P i).Q).index ((d i) ⁻¹' {D.c})
        ((d i) ⁻¹' equisingularValues L D))) ∧
    ∀ (I : Type) (e : I → LocalWeightedDatum M (WeilAt F)) (P : ∀ j, StableFibres (e j).Y)
      (d : ∀ j, (P j).T → D.param.T) (A : Tests.{0,0}) (K : Filter (Dist A))
      (S R : ∀ j, Dist A →ₗ[ℂ] Dist (e j).Y.tests),
      (∀ j, FibreGermMap D (e j) (P j) (d j)) →
      (∀ j, let Q := stableTests (e j).Y.s (P j).Q
            ∀ f, (∀ x, d j (Q.point x) = D.c → Q.fn f x = 0) →
              ∀ᶠ δ in K, S j δ ((e j).Y.tests.classOf f) = R j δ ((e j).Y.tests.classOf f)) →
      TargetGermCharts D e K S R (fun j => weightedProjection A (e j).Y.tests
        (stableTests (e j).Y.s (P j).Q).index ((d j) ⁻¹' {D.c}) (S j) (R j))

end Langlands.Stabilization.Ordinary.Local
