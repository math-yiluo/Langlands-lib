import Langlands.Stabilization.Local.Weighted.GermConsequences

/-! # From the integral identities to the Shalika germs -/

open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Local.Weighted

/-- The final deductions in MW III.7.4(iii) and III.7.6(iii) for given
developments of II.2.3, II.2.5 and II.2.6. -/
def GermConsequencesLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (t : LocalTriplet X) (L : SourceLevi X M) (D : GermCentre M) (U : GermCentre X),
    U.Contains L D →
    (∀ (C : ComparisonInputs t L) (P : ComparisonDomain) (Q : GermPairDomain),
      EndoscopicWeightedIdentity C →
      LocalInductionHypotheses (ComparisonAssertion P) t L →
      LocalInductionHypotheses (GermPairAssertion Q) t L →
      ∀ (H : Type) [Fintype H] (m : H → GermPairTerm P Q t L D) gE g,
        D.Expansion U (equisingularSupport L) (C.E.integral C.stable)
          (∑ i, ((m i).rows.E.integral (m i).rows.stable).comp (m i).gE) gE →
        D.Expansion U (equisingularSupport L) C.invariant.integral
          (∑ i, (m i).rows.invariant.integral.comp (m i).g) g →
        EndoscopicGermIdentity L D U gE g) ∧
    ∀ (S : StableInputs t L) (P : StabilityDomain) (Q : StableGermDomain),
      StableWeightedStability S →
      LocalInductionHypotheses (StabilityAssertion P) t L →
      LocalInductionHypotheses (StableGermAssertion Q) t L →
      ∀ (B : LocalSystemB X) (H : Type) [Fintype H] (m : H → StableGermTerm P Q S D) g,
        D.Expansion U (stableEquisingularSupport L S.levi) (S.integral B)
          (∑ i, ((m i).rows.integral B).comp (m i).g) g →
        StableGermValues S D U g

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.GermConsequencesLaws
