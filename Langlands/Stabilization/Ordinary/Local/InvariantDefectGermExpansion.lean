import Langlands.Stabilization.Ordinary.Local.IntermediateGermCancellation
import Langlands.Stabilization.Ordinary.Local.GermCentreRows

/-! # The ordinary diagonal defect and its singular values -/

open Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false
universe w

namespace Langlands.Stabilization.Ordinary.Local

/-- Equation (3.4) with the ambient contribution subtracted, on a specified
part of the stable fibre. For tests killing the ambient difference, vanishing
on nearby ambient regular rows is equivalent to vanishing at the centre. -/
def InvariantDefectGermExpansionStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F)
    (t : LocalTriplet X) (L : SourceLevi X M) (D : GermCentre M) (U : GermCentre X)
    (P : ComparisonDomain) (Q : GermPairDomain),
    LocalInductionHypotheses (ComparisonAssertion P) t L →
    LocalInductionHypotheses (GermPairAssertion Q) t L →
    ∀ (H : Type) [Fintype H] (m : H → GermPairTerm P Q t L D)
      (C : ComparisonInputs t L) (gE g : Dist M.tests →ₗ[ℂ] Dist X.tests),
      PairedGermExpansion C U m gE g →
      ∀ (V : OrbitCut (rationalTwist M.α)) (O : Set (rationalPoints M.G)),
        overSemisimple M.α O = overSemisimple M.α (D.param.fibre D.c) ∩ V.carrier →
        let A := M.tests
        let B := sourceOver M O
        let R := (regularNear A D.index {D.c} ⊓ 𝓟 {i : Regular M.α | i.val ∈ V.carrier}) ⊓
          𝓟 L.L.regular
        let E := weightedDefect C
        let d := fun i f => E (A.eval i) f - (gE - g) (A.eval i) f
        FiniteDimensional ℂ B ∧
        (∃ ε : X.tests.Q →ₗ[ℂ] A.Test, ∀ f : X.tests.Q,
          (∀ δ ∈ B, δ (A.classOf (ε f)) = E δ f) ∧
          ∀ᶠ i in R, A.eval i (A.classOf (ε f)) = d i f) ∧
        ∀ f : X.tests.Q,
          (∀ (J : Type w) [Fintype J] (b : Module.Basis J ℂ B),
            ∀ᶠ i in R, d i f = ∑ j, rowGermCoord b (D.ordinary (A.eval i)) j * E (b j).val f) ∧
          (∀ q : A.Q, (∀ᶠ i in R, A.eval i q = d i f) ↔ ∀ δ ∈ B, δ q = E δ f) ∧
          ((∀ᶠ i in R, gE (A.eval i) f = g (A.eval i) f) →
            ((∀ᶠ i in R, E (A.eval i) f = 0) ↔ ∀ δ ∈ B, E δ f = 0))

end Langlands.Stabilization.Ordinary.Local
