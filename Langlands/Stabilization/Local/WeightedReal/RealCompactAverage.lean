import Langlands.Stabilization.Local.WeightedReal.Equisingular
import Langlands.Analysis.Local.CompactFactorizationRightModular

/-! # Compact averaging and absolute estimates on real twisted orbits -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open Langlands.GroupScheme Langlands.Endoscopy SimultaneousTransfer Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj ENNReal SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- A modular-covariant measure and a compact factor yield invariant orbital
measures and compact support bounds on every orbit of positive mass. -/
def RealCompactAverageStatement
    {M : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] (τ : M ≅ M)
    {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    [LocallyCompactSpace P] [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P]
    (i : P →* rationalPoints M) (K : Subgroup (rationalPoints M))
    (dm : Measure (rationalPoints M)) [dm.IsHaarMeasure] [dm.IsMulRightInvariant]
    (dk : Measure K) [dk.IsHaarMeasure] (σ : Measure (rationalPoints M))
    [IsFiniteMeasureOnCompacts σ] : Prop :=
  let B := rationalTwist τ
  let ν := (dk.prod σ).map (fun t => B.conj t.1.val t.2)
  let S := fun p => Set.range fun x => B.conj x p
  IsClosedEmbedding i → IsCompact (K : Set (rationalPoints M)) →
  (∀ g, ∃ q : P, ∃ k ∈ K, i q * k = g) →
  (∀ q, σ.map (B.conj (i q)) = (Measure.modularCharacter q : ℝ≥0∞) • σ) →
  ν.Regular ∧ (∀ x, MeasurePreserving (B.conj x) ν ν) ∧
  ∀ p, ν (S p) = dk Set.univ * σ (S p) ∧
    (σ (S p) ≠ 0 → ∀ (C : RealCentralizer τ p) (m : OrbitMeasure dm (neutralPoints C.i)),
      let h := (schemeCentralizer M τ p C.Z C.i C.represents).2.1
      let ρ := m.ν.map (cosetOrbit B p h)
      IsFiniteMeasureOnCompacts ρ ∧ (∃ c : ℝ, 0 < c ∧ ρ = ENNReal.ofReal c • ν.restrict (S p)) ∧
        ∀ w : rationalPoints M →* ℂˣ, Continuous (fun x => (w x : ℂ)) →
          (∀ x, ‖(w x : ℂ)‖ = 1) → ∀ L : Set (rationalPoints M), IsCompact L →
          ∀ (f : rationalPoints M → ℂ) (b : ℝ), Continuous f → tsupport f ⊆ L →
            (∀ x, ‖f x‖ ≤ b) →
            let d := weightedOrbit B p h w f
            Integrable d m.ν ∧ (∫ q, ‖d q‖ ∂m.ν) ≤ ρ.real L * b)

#check RealCompactAverageStatement

end Langlands.Stabilization.Local.WeightedReal
