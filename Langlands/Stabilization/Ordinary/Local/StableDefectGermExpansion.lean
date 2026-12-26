import Langlands.Stabilization.Ordinary.Local.RowGermCoordinates
import Langlands.Stabilization.Local.Weighted.GermConsequences

/-! # Stable diagonal expansion and recovery on the ambient stable kernel -/

noncomputable section
open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false
universe w

namespace Langlands.Stabilization.Ordinary.Local

/-- Induction gives stable middle terms. On each unstable test the weighted
row minus its top term has the stable diagonal expansion. If that top term
vanishes on the test, vanishing on nearby ambient regular stable rows is
equivalent to vanishing on the stable singular space. -/
def StableDefectGermExpansionStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F)
    (t : LocalTriplet X) (L : SourceLevi X M) (S : StableInputs t L)
    (D : GermCentre M) (U : GermCentre X) (P : StabilityDomain) (Q : StableGermDomain),
    LocalInductionHypotheses (StabilityAssertion P) t L →
    LocalInductionHypotheses (StableGermAssertion Q) t L →
    ∀ (Z : LocalSystemB X) (H : Type) [Fintype H] (m : H → StableGermTerm P Q S D)
      (g : Dist M.tests →ₗ[ℂ] Dist X.tests),
      let E := S.integral Z
      let J := ∑ i, ((m i).rows.integral Z).comp (m i).g
      let V := stableEquisingularSupport L S.levi
      D.Expansion U V E J g →
      let A := M.tests
      let B := stableSourceOver M S.levi (D.param.fibre D.c)
      let R := regularNear A D.index {D.c} ⊓ 𝓟 L.L.regular
      let r := stableRow A (sourceRows M S.levi)
      let K := stableKernel X.tests (sourceRows X S.ambient)
      let d := fun i f => E (r i) f - g (r i) f
      (∀ᶠ δ in D.near V, J δ ∈ stableDual X.tests (sourceRows X S.ambient)) ∧
      FiniteDimensional ℂ B ∧
      (∃ ε : X.tests.Q →ₗ[ℂ] A.Test, ∀ f : X.tests.Q,
        (∀ δ ∈ B, δ (A.classOf (ε f)) = E δ f) ∧
        (f ∈ K → ∀ᶠ i in R, r i (A.classOf (ε f)) = d i f)) ∧
      ∀ f ∈ K,
        (∀ (I : Type w) [Fintype I] (b : Module.Basis I ℂ B),
          ∀ᶠ i in R, d i f = ∑ j, rowGermCoord b (D.ordinary (r i)) j * E (b j).val f) ∧
        (∀ q : A.Q, (∀ᶠ i in R, r i q = d i f) ↔ ∀ δ ∈ B, δ q = E δ f) ∧
        ((∀ᶠ i in R, g (r i) f = 0) →
          ((∀ᶠ i in R, E (r i) f = 0) ↔ ∀ δ ∈ B, E δ f = 0))

end Langlands.Stabilization.Ordinary.Local
