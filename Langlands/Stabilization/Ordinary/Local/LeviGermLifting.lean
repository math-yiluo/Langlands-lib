import Langlands.Stabilization.Ordinary.Local.EndoscopicGermExpansion

/-! # Decomposing nearby distributions over a common semisimple parameter -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} {L : SourceLevi X M}

/-- A common parameter on each regular row, invariant under rational conjugation
on all points downstairs. The selected regular rows determine stable tests. -/
def MatchingGermParameter (D : GermCentre M) (e : LocalWeightedDatum M (WeilAt F))
    (Q : StableParameter e.Y.E D.param.T) : Prop :=
  e.pair.rows.Determines ∧
  (∀ g y, Q.value ((rationalTwist e.Y.θ).conj g y) = Q.value y) ∧
  ∀ j : e.pair.rows.regular, ∀ k ∈ (e.pair.rows.coeff j).support,
    D.index k = (stableTests e.Y.s Q).index j.val

/-- Parameter values attained on rational equisingular classes of the source Levi. -/
def equisingularValues (L : SourceLevi X M) (D : GermCentre M) : Set D.param.T :=
  {c | ∃ O, EquisingularClass L false O ∧ ∃ p ∈ O, D.param.P.value p = c}

/-- Nearby stable inputs, restricted to the equisingular parameter values. -/
noncomputable def leviGermFilter (L : SourceLevi X M) (D : GermCentre M)
    (e : LocalWeightedDatum M (WeilAt F)) (Q : StableParameter e.Y.E D.param.T) :
    Filter (Dist e.Y.tests) :=
  nearIn e.Y.tests (stableTests e.Y.s Q).index {D.c}
    (supportedOn e.Y.tests (stableTests e.Y.s Q).index (equisingularValues L D) ⊓ stableGeom e.Y :
      Submodule ℂ (Dist e.Y.tests))

/-- Ordinary transfer admits lifts preserving any set of parameter values.
The lifts over the equisingular values can be taken near the given centre. -/
def LeviGermLiftingStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F)
    (L : SourceLevi X M) (D : GermCentre M) (E : LeviTransfers L)
    (Q : ∀ i, StableParameter (E.levi i).Y.E D.param.T),
    (∀ i, MatchingGermParameter D (E.levi i) (Q i)) →
    (∀ U : Set D.param.T, ∀ δ ∈ sourceGeom M, δ ∈ supportedOn M.tests D.index U →
      ∃ d : E.inputs, E.transfer d = δ ∧ ∀ i, (d i).val ∈
        supportedOn (E.levi i).Y.tests (stableTests (E.levi i).Y.s (Q i)).index U) ∧
    ∃ B, LocalGermLifts E D B (fun i => leviGermFilter L D (E.levi i) (Q i))

end Langlands.Stabilization.Ordinary.Local
