import Langlands.Stabilization.Ordinary.Local.StableDefectGermExpansion

/-! # Stable top germs and the diagonal on unstable tests -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false
universe w

namespace Langlands.Stabilization.Ordinary.Local

/-- For the stable source, (3.7) on the unstable kernel characterizes stable
top values under the expansion and intermediate induction hypotheses. -/
def StableGermDiagonalStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (S : StableInputs t L)
    (D : GermCentre M) (U : GermCentre X) (P : StabilityDomain) (Q : StableGermDomain),
    LocalInductionHypotheses (StabilityAssertion P) t L →
    LocalInductionHypotheses (StableGermAssertion Q) t L →
    ∀ (Z : LocalSystemB X) (H : Type) [Fintype H] (m : H → StableGermTerm P Q S D)
      (g : Dist M.tests →ₗ[ℂ] Dist X.tests),
    let E := S.integral Z
    let J := ∑ i, ((m i).rows.integral Z).comp (m i).g
    let V := stableEquisingularSupport L S.levi
    D.Expansion U V E J g →
    let K := stableKernel X.tests (sourceRows X S.ambient)
    let B := stableSourceOver M S.levi (D.param.fibre D.c)
    let R := regularNear M.tests D.index {D.c} ⊓ 𝓟 L.L.regular
    let r := stableRow M.tests (sourceRows M S.levi)
    (StableGermValues S D U g ↔
      ∀ f ∈ K, ∀ᶠ δ in D.near V, E δ f = E (D.ordinary δ) f) ∧
    (StableGermValues S D U g →
      FiniteDimensional ℂ B ∧
      (∃ ε : X.tests.Q →ₗ[ℂ] M.tests.Test, ∀ f : X.tests.Q,
        (∀ δ ∈ B, δ (M.tests.classOf (ε f)) = E δ f) ∧
        (f ∈ K → ∀ᶠ δ in D.near V, δ (M.tests.classOf (ε f)) = E δ f)) ∧
      ∀ f ∈ K,
        (∀ (I : Type w) [Fintype I] (b : Module.Basis I ℂ B),
          ∀ᶠ δ in D.near V, E δ f = ∑ j, rowGermCoord b (D.ordinary δ) j * E (b j).val f) ∧
        (∀ q : M.tests.Q,
          ((∀ᶠ i in R, r i q = E (r i) f) ↔ ∀ δ ∈ B, δ q = E δ f) ∧
          ((∀ᶠ δ in D.near V, δ q = E δ f) ↔ ∀ δ ∈ B, δ q = E δ f)) ∧
        ((∀ᶠ i in R, E (r i) f = 0) ↔ ∀ δ ∈ B, E δ f = 0) ∧
        ((∀ᶠ δ in D.near V, E δ f = 0) ↔ ∀ δ ∈ B, E δ f = 0))

end Langlands.Stabilization.Ordinary.Local
