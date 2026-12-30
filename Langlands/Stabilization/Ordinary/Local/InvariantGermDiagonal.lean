import Langlands.Stabilization.Ordinary.Local.InvariantDefectGermExpansion

/-! # The invariant diagonal for a common top germ -/

open Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false
universe w

namespace Langlands.Stabilization.Ordinary.Local

/-- The diagonal, its realization by tests, and detection on each rational cut. -/
def InvariantGermDiagonal {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (C : ComparisonInputs t L)
    (D : GermCentre M) : Prop :=
  let E := weightedDefect C
  let K := D.near (equisingularSupport L)
  let r := M.tests.eval
  (∀ f : X.tests.Q, ∀ᶠ δ in K, E δ f = E (D.ordinary δ) f) ∧
  (∀ (J : Type w) [Fintype J] (b : Module.Basis J ℂ D.distributions) (f : X.tests.Q),
    ∀ᶠ δ in K, E δ f = ∑ j, rowGermCoord b (D.ordinary δ) j * E (b j).val f) ∧
  (∀ (f : X.tests.Q) (q : M.tests.Q),
    (∀ᶠ δ in K, δ q = E δ f) ↔ ∀ δ ∈ D.distributions, δ q = E δ f) ∧
  ∃ ε : X.tests.Q →ₗ[ℂ] M.tests.Test, ∀ f : X.tests.Q,
    let q := M.tests.classOf (ε f)
    (∀ᶠ δ in K, δ q = E δ f) ∧
    (∀ δ ∈ D.distributions, δ q = E δ f) ∧
    ∀ (V : OrbitCut (rationalTwist M.α)) (O : Set (rationalPoints M.G)),
      overSemisimple M.α O = overSemisimple M.α (D.param.fibre D.c) ∩ V.carrier →
      let B := sourceOver M O
      let R := (regularNear M.tests D.index {D.c} ⊓ 𝓟 {i : Regular M.α | i.val ∈ V.carrier}) ⊓
        𝓟 L.L.regular
      FiniteDimensional ℂ B ∧
      (∀ δ ∈ B, δ q = E δ f) ∧
      (∀ (J : Type w) [Fintype J] (b : Module.Basis J ℂ B),
        ∀ᶠ i in R, E (r i) f = ∑ j, rowGermCoord b (D.ordinary (r i)) j * E (b j).val f) ∧
      (∀ p : M.tests.Q, (∀ᶠ i in R, r i p = E (r i) f) ↔ ∀ δ ∈ B, δ p = E δ f) ∧
      ((∀ᶠ i in R, E (r i) f = 0) ↔ ∀ δ ∈ B, E δ f = 0)

/-- Passage from (3.3) to (3.4) under local induction and equality of the top germs. -/
def InvariantGermDiagonalStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (C : ComparisonInputs t L)
    (D : GermCentre M) (U : GermCentre X) (P : ComparisonDomain) (Q : GermPairDomain),
    LocalInductionHypotheses (ComparisonAssertion P) t L →
    LocalInductionHypotheses (GermPairAssertion Q) t L →
    ∀ (H : Type) [Fintype H] (m : H → GermPairTerm P Q t L D)
      (g : Dist M.tests →ₗ[ℂ] Dist X.tests),
      PairedGermExpansion C U m g g → InvariantGermDiagonal.{w} C D

end Langlands.Stabilization.Ordinary.Local
