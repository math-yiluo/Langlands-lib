import Langlands.Stabilization.Ordinary.Local.InvariantDefectGermExpansion
import Langlands.Stabilization.Ordinary.Local.StableDefectGermExpansion

/-! # Recovery on the full geometric distribution spaces -/

open Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- Cover every nonempty semisimple fibre of one parameter by a centre
for that fibre. The parameter spaces used in the local charts may vary. -/
def GermCentreCover {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {M : SourceSpace F} (W : Set (GermCentre M)) : Prop :=
  ∃ p : StableClassParameter M, ∀ c, (p.fibre c).Nonempty →
    ∃ D ∈ W, D.param.fibre D.c = p.fibre c

/-- Passage from the regular identities and germ comparisons to the measured
identities on all geometric distributions, including singular inputs. -/
def GermCentreRecoveryStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (W : Set (GermCentre M)),
    GermCentreCover W →
    sourceGeom M = ⨆ D ∈ W, D.distributions ∧
    (∀ R : StableSource M, stableSourceGeom M R =
      ⨆ D ∈ W, stableSourceOver M R (D.param.fibre D.c)) ∧
    (∀ (C : ComparisonInputs t L) (P : ComparisonDomain) (Q : GermPairDomain),
      LocalInductionHypotheses (ComparisonAssertion P) t L →
      LocalInductionHypotheses (GermPairAssertion Q) t L →
      EndoscopicWeightedIdentityRegular C →
      (∀ D ∈ W, ∃ (U : GermCentre X) (H : Type) (_ : Fintype H)
        (m : H → GermPairTerm P Q t L D) (gE g : Dist M.tests →ₗ[ℂ] Dist X.tests),
        U.Contains L D ∧ PairedGermExpansion C U m gE g) →
      (EndoscopicWeightedIdentity C ↔
        ∀ D ∈ W, ∀ (U : GermCentre X) (H : Type) [Fintype H]
          (m : H → GermPairTerm P Q t L D) (gE g : Dist M.tests →ₗ[ℂ] Dist X.tests),
          U.Contains L D → PairedGermExpansion C U m gE g → EndoscopicGermIdentity L D U gE g)) ∧
    ∀ (S : StableInputs t L) (P : StabilityDomain) (Q : StableGermDomain),
      LocalInductionHypotheses (StabilityAssertion P) t L →
      LocalInductionHypotheses (StableGermAssertion Q) t L →
      (∀ Z, S.RegularStability Z) →
      (∀ Z, ∀ D ∈ W, ∃ (U : GermCentre X) (H : Type) (_ : Fintype H)
        (m : H → StableGermTerm P Q S D) (g : Dist M.tests →ₗ[ℂ] Dist X.tests),
        U.Contains L D ∧ D.Expansion U (stableEquisingularSupport L S.levi) (S.integral Z)
          (∑ i, ((m i).rows.integral Z).comp (m i).g) g) →
      (StableWeightedStability S ↔
        ∀ Z, ∀ D ∈ W, ∀ (U : GermCentre X) (H : Type) [Fintype H]
          (m : H → StableGermTerm P Q S D) (g : Dist M.tests →ₗ[ℂ] Dist X.tests),
          U.Contains L D → D.Expansion U (stableEquisingularSupport L S.levi) (S.integral Z)
            (∑ i, ((m i).rows.integral Z).comp (m i).g) g → StableGermValues S D U g)

end Langlands.Stabilization.Ordinary.Local
