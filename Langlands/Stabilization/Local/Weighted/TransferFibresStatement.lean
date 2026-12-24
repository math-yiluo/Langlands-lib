import Langlands.Stabilization.Local.Weighted.TransferFibres

/-! # The reduction to individual transfers in MW III.7.4–5 -/

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer

namespace Langlands.Stabilization.Local.Weighted

def TransferFibresLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F],
    (∀ (Y : StableSpace F) (D : StableFibres Y), stableGeom Y = ⨆ c, D.over c) ∧
    ∀ {X M : SourceSpace F} (t : LocalTriplet X) (L : SourceLevi X M) (laws : DescentLaws.{0}),
      (∀ (E : LeviTransfers L) (D : E.Fibres), sourceGeom M = E.fibreSpan D) ∧
      (∀ (C : ComparisonInputs t L) (D : C.E.Fibres),
        (EndoscopicWeightedIdentity C ↔ C.onFibres D) ∧
        ∀ P : ComparisonDomain, LocalInductionHypotheses (ComparisonAssertion P) t L →
          C.expands →
          EndoscopicWeightedIdentityRegular C → FibreDevelopments P C laws D →
          EndoscopicWeightedIdentity C) ∧
      ∀ (C : ComparisonInputsB t L) (D : C.E.Fibres) (P : SystemDomain),
        LocalInductionHypotheses (SystemDomain.assertion P) t L →
        (∀ B, (C.atSystem B).expands) →
        (∀ B, EndoscopicWeightedIdentityRegular (C.atSystem B)) →
        (∀ B, FibreDevelopments (SystemDomain.rows P) (C.atSystem B) laws D) →
        EndoscopicWeightedIdentityB C

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.TransferFibresLaws
