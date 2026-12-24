import Langlands.Stabilization.Local.Weighted.StableLeading

/-! # Stable lifting and stability by separating the maximal class -/

open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Local.Weighted

open Expansions

def StableLeadingLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (t : LocalTriplet X) (L : SourceLevi X M) (S : StableInputs t L)
    (D : StableClassParameter M) (c : D.T) (laws : DescentLaws.{0}),
    S.ConstantStable laws → ∀ A : StableCentralChart S D c laws, A.InductionLift →
      (∀ J (v : D.inputs S.levi c), A.LiftAt J v ↔
        ∀ f ∈ stableKernel X.tests (sourceRows X S.ambient),
          A.row.evaluate J (A.test f) (A.row.sigma J v) = 0) ∧
      ∀ (P : StabilityDomain) (B : LocalSystemB X),
        LocalInductionHypotheses (StabilityAssertion P) t L →
        S.Equisingular B → S.RegularStability B →
        (∀ v : D.inputs S.levi c, v.val ∈ stableSourceOver M S.levi (D.fibre c) →
          Nonempty (LeadingDevelopment P B A v) →
            A.Lifts v ∧ S.integral B v.val ∈ stableDual X.tests (sourceRows X S.ambient)) ∧
        ((∀ v : D.inputs S.levi c, v.val ∈ stableSourceOver M S.levi (D.fibre c)) →
          (∀ v : D.inputs S.levi c, v ≠ 0 → Nonempty (LeadingDevelopment P B A v)) →
          ∀ J ∈ A.row.indices none, ∃! τ : A.LiftMap J,
            (stableCoefficient (D.atClass c) (sourceRows M S.levi) A.row.r
              (rationalU F A.N A.row.S A.row.n J)).comp τ = A.row.sigma J)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.StableLeadingLaws
