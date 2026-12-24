import Langlands.Stabilization.Local.Weighted.Endoscopic

/-! # The local theorems of MW II.1.10 and II.1.16 -/

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Local.Weighted

/-- MW II.1.10. For each system the row on stable geometric inputs
annihilates the kernel of the stable orbital quotient. -/
def StableWeightedStability {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (S : StableInputs t L) : Prop :=
  ∀ B : LocalSystemB X,
    MeasuredStability M X S.ambient (stableSourceGeom M S.levi) (S.integral B)

/-- MW II.1.16(i), on the whole geometric source. -/
def EndoscopicWeightedIdentity {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (C : ComparisonInputs t L) : Prop :=
  MeasuredAgreement M X (sourceGeom M) (C.E.integral C.stable) C.invariant.integral

/-- MW II.1.16(ii), for every system in the quasi-split inner case. -/
def EndoscopicWeightedIdentityB {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (C : ComparisonInputsB t L) : Prop :=
  ∀ B : LocalSystemB X,
    MeasuredAgreement M X (sourceGeom M) (C.E.integral (C.variant B))
      (C.inner.invariant B).integral

/-- MW III.7.4(1), the strongly regular restriction of II.1.16(i). -/
def EndoscopicWeightedIdentityRegular {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    {X M : SourceSpace F} {t : LocalTriplet X} {L : SourceLevi X M}
    (C : ComparisonInputs t L) : Prop :=
  MeasuredAgreement M X (regularGeom L) (C.E.integral C.stable) C.invariant.integral

/-- Simultaneous assertions indexed by all non-archimedean fields,
local triplets and Levi spaces. -/
abbrev LocalAssertions :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F},
    LocalTriplet X → SourceLevi X M → Prop

/-- The local part of the induction hypotheses of MW II.1.1. The second
clause compares the images of the Levi spaces inside the fixed ambient chart. -/
def LocalInductionHypotheses (P : LocalAssertions)
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (t : LocalTriplet X) (L : SourceLevi X M) : Prop :=
  (∀ {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] {Y N : SourceSpace K}
    (s : LocalTriplet Y), TripletPrior s.kind s.dimSC t.kind t.dimSC →
      ∀ A : SourceLevi Y N, P s A) ∧
  ∀ {N : SourceSpace F} (A : SourceLevi X N),
    Set.range L.L.chart.j ⊂ Set.range A.L.chart.j → P t A

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.StableWeightedStability
#check Langlands.Stabilization.Local.Weighted.EndoscopicWeightedIdentity
#check Langlands.Stabilization.Local.Weighted.EndoscopicWeightedIdentityB
#check Langlands.Stabilization.Local.Weighted.EndoscopicWeightedIdentityRegular
#check Langlands.Stabilization.Local.Weighted.LocalInductionHypotheses
