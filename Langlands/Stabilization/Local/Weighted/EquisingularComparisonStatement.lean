import Langlands.Stabilization.Local.Weighted.EquisingularComparison

/-! # From regular support to equisingular classes -/

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

/-- Stable detection, lifting in the ambient-regular locus, and the two
implications of MW II.2.10 under the equisingular germ formulas. -/
def EquisingularComparisonLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} (L : SourceLevi X M),
    (∀ R : StableSource M, ∀ f : M.tests.Q,
      (∀ p ∈ L.L.regular, stableRow M.tests (sourceRows M R) p f = 0) →
      f ∈ stableKernel M.tests (sourceRows M R)) ∧
    (∀ O (g : Dist M.tests →ₗ[ℂ] Dist M.tests),
      (OrdinaryOnRows L false O M.tests.eval g → ∀ U : RowNeighborhood M O false,
        sourceOver M O ≤ (nearbySpan L M.tests.eval U).map g) ∧
      ∀ R : StableSource M, let r := stableRow M.tests (sourceRows M R)
      OrdinaryOnRows L true O r g → ∀ U : RowNeighborhood M O true,
        sourceOver M O ⊓ stableDual M.tests (sourceRows M R) ≤ (nearbySpan L r U).map g) ∧
    ∀ t : LocalTriplet X,
      (∀ C : ComparisonInputs t L,
        EquisingularExpansion L false M.tests.eval {C.E.integral C.stable, C.invariant.integral} →
        EndoscopicWeightedIdentityRegular C → ∀ O, EquisingularClass L false O →
          MeasuredAgreement M X (sourceOver M O) (C.E.integral C.stable) C.invariant.integral) ∧
      ∀ (S : StableInputs t L) (B : LocalSystemB X),
        EquisingularExpansion L true (stableRow M.tests (sourceRows M S.levi)) {S.integral B} →
        MeasuredStability M X S.ambient
          (regularGeom L ⊓ stableDual M.tests (sourceRows M S.levi)) (S.integral B) →
        ∀ O, EquisingularClass L true O → MeasuredStability M X S.ambient
          (sourceOver M O ⊓ stableDual M.tests (sourceRows M S.levi)) (S.integral B)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.EquisingularComparisonLaws
