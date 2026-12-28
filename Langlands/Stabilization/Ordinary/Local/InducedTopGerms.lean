import Langlands.Stabilization.Local.TwistedCuspidal
import Langlands.Stabilization.Ordinary.Local.IntermediateGermCancellation

/-! # The top germ identity on properly induced arguments -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Local.Twisted

set_option autoImplicit false

universe z

namespace Langlands.Stabilization.Ordinary.Local

/-- Comparison on the common germ filter, and on the inducing germ filter
when the parameters are related by a continuous map on regular indices. -/
def InducedTopGermsStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M R : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
    {P : ComparisonDomain} {Q : GermPairDomain} {U : SourceLevi M R} {K : SourceLevi X R}
    {E : LeviTransfers K} {V : Type z} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {Λ : Type} [Fintype Λ] (T : InducedRows C P U K E V Λ)
    (A : GermCentre R) (D : GermCentre M) (B : GermCentre X), D.Contains U A →
    LocalInductionHypotheses (ComparisonAssertion P) t L →
    LocalInductionHypotheses (GermPairAssertion Q) t L →
    ∀ {H : Type} [Fintype H] (m : H → GermPairTerm P Q t L D) gE g,
    PairedGermExpansion C B m gE g →
    let N := D.near (equisingularSupport L)
    let W := sourceGeom R ⊓ (equisingularSupport L).comap T.c.dualMap
    let agrees := fun δ => gE (T.c.dualMap δ) = g (T.c.dualMap δ) ∧ g (T.c.dualMap δ) ∈ B.distributions
    (∀ᶠ δ in A.near (sourceGeom R) ⊓ comap T.c.dualMap N, agrees δ) ∧
    ∀ d : A.param.T → D.param.T, Continuous d → d A.c = D.c →
      (∀ p : U.L.regular, d (A.index p.val) = D.index (U.L.ambient p)) →
      (∀ S, ∀ δ ∈ supportedOn R.tests A.index (d ⁻¹' S),
        T.c.dualMap δ ∈ supportedOn M.tests D.index S) ∧
      Tendsto T.c.dualMap (A.near W) N ∧ ∀ᶠ δ in A.near W, agrees δ

end Langlands.Stabilization.Ordinary.Local
