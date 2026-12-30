import Langlands.Stabilization.Ordinary.Local.EllipticUnipotentGermComparison
import Langlands.Stabilization.Ordinary.Local.InvariantDefectGermExpansion
import Langlands.Stabilization.Ordinary.Local.ParabolicGermTests

/-! # The invariant diagonal on restricted tests -/

open Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Local.Weighted.Expansions Langlands.Stabilization.Local.Twisted
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false
universe w

namespace Langlands.Stabilization.Ordinary.Local

/-- The passage from (3.3) to (3.4) at an ambient fibre where the test is
locally cuspidal, including recovery over a rational orbit cut. -/
def InvariantCentralDiagonalStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (C : ComparisonInputs t L)
    (D : GermCentre M) (U : GermCentre X) (P : ComparisonDomain) (Q : GermPairDomain)
    (laws : RowLaws.{0}) {I : Type} {Y : I → SourceSpace F} (A : ∀ i, SourceLevi M (Y i))
    {K : Type} [Finite K] {Z : K → SourceSpace F} (B : ∀ k, SourceLevi X (Z k)),
    L.L.IsProper → M.D.Coherent → X.D.Coherent → M.LeviCover Y A → X.LeviCover Z B →
    (∀ i, HasInducedComparisonRows C P (A i)) →
    LocalInductionHypotheses (ComparisonAssertion P) t L →
    LocalInductionHypotheses (GermPairAssertion Q) t L →
    (∀ f ∈ X.elliptic, ∀ p ∈ L.L.regular, EllipticAt M.α p.val →
      weightedDefect C (M.tests.eval p) f = 0) →
    EquisingularExpansion L false M.tests.eval {C.E.integral C.stable, C.invariant.integral} →
    D.distributions ≤ Submodule.span ℂ (cuspidalComparisonGenerators P C laws.toDescentLaws) →
    ∀ (H : Type) [Fintype H] (m : H → GermPairTerm P Q t L D) gE g,
    PairedGermExpansion C U m gE g →
    let E := weightedDefect C
    let N := Germs.locallyCuspidal U
    (∀ f ∈ N, ∀ᶠ δ in D.near (equisingularSupport L),
      gE δ f = g δ f ∧ E δ f = E (D.ordinary δ) f) ∧
    ∀ (V : OrbitCut (rationalTwist M.α)) (O : Set (rationalPoints M.G)),
      overSemisimple M.α O = overSemisimple M.α (D.param.fibre D.c) ∩ V.carrier →
      let W := sourceOver M O
      let R := (regularNear M.tests D.index {D.c} ⊓ 𝓟 {i : Regular M.α | i.val ∈ V.carrier}) ⊓
        𝓟 L.L.regular
      let r := M.tests.eval
      FiniteDimensional ℂ W ∧
      (∃ ε : X.tests.Q →ₗ[ℂ] M.tests.Test, ∀ f : X.tests.Q,
        (∀ δ ∈ W, δ (M.tests.classOf (ε f)) = E δ f) ∧
        (f ∈ N → ∀ᶠ i in R, r i (M.tests.classOf (ε f)) = E (r i) f)) ∧
      ∀ f ∈ N,
        (∀ (J : Type w) [Fintype J] (b : Module.Basis J ℂ W),
          ∀ᶠ i in R, E (r i) f = ∑ j, rowGermCoord b (D.ordinary (r i)) j * E (b j).val f) ∧
        (∀ q : M.tests.Q, (∀ᶠ i in R, r i q = E (r i) f) ↔ ∀ δ ∈ W, δ q = E δ f) ∧
        ((∀ᶠ i in R, E (r i) f = 0) ↔ ∀ δ ∈ W, E δ f = 0)

end Langlands.Stabilization.Ordinary.Local
