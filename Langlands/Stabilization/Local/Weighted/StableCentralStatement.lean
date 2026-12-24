import Langlands.Stabilization.Local.Weighted.StableCentral

/-! # The stability implication of MW III.7.6(ii) -/

open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Local.Weighted

def StableCentralLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (t : LocalTriplet X) (L : SourceLevi X M) (S : StableInputs t L)
    (D : StableClassParameter M) (laws : DescentLaws.{0}), S.ConstantStable laws →
      (∀ c (A : StableCentralChart S D c laws) (v : D.inputs S.levi c), A.Lifts v →
        ∀ f ∈ stableKernel X.tests (sourceRows X S.ambient), A.top v f = 0) ∧
      ∀ P : StabilityDomain, LocalInductionHypotheses (StabilityAssertion P) t L →
        (∀ B, S.Equisingular B) → (∀ B, S.RegularStability B) →
        (∀ B, S.Developments P D laws B) → StableWeightedStability S

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.StableCentralLaws
