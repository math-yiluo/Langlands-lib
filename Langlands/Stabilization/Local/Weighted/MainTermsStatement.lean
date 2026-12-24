import Langlands.Stabilization.Local.Weighted.Statements

/-! # Criteria for the local theorems on the transfer families -/

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer

namespace Langlands.Stabilization.Local.Weighted

/-- The stable kernel test and the three transfer tests for MW II.1.10,
II.1.16 and III.7.4(1). -/
def MainTermsLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (t : LocalTriplet X) (L : SourceLevi X M),
    (∀ S : StableInputs t L, StableWeightedStability S ↔
      ∀ (B : LocalSystemB X) (δ : stableSourceGeom M S.levi)
        (f : X.tests.Q), f ∈ stableKernel X.tests (sourceRows X S.ambient) →
        (S.invariant B).integral δ.val f =
          ∑ i, (matrixCenterIndex (S.E.entry i).datum : ℂ)⁻¹ *
            S.lower B i δ ((S.E.entry i).transfer f)) ∧
    (∀ C : ComparisonInputs t L,
      (EndoscopicWeightedIdentity C ↔
        ∀ d, C.E.weighted C.stable d = C.invariant.integral (C.E.transfer d)) ∧
      (EndoscopicWeightedIdentityRegular C ↔
        ∀ d, C.E.transfer d ∈ regularGeom L →
          C.E.weighted C.stable d = C.invariant.integral (C.E.transfer d)) ∧
      (EndoscopicWeightedIdentity C → EndoscopicWeightedIdentityRegular C)) ∧
    ∀ C : ComparisonInputsB t L, EndoscopicWeightedIdentityB C ↔
      ∀ B d, C.E.weighted (C.variant B) d = (C.inner.invariant B).integral (C.E.transfer d)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.MainTermsLaws
