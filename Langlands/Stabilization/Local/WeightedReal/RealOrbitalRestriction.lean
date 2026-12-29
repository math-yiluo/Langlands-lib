import Langlands.Stabilization.Local.WeightedReal.Equisingular

/-! # Restriction of a real invariant measure to a twisted orbit -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy SimultaneousTransfer Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Comparison with the neutral quotient measure on every twisted orbit
charged by an invariant measure finite on compact sets. -/
def RealOrbitalRestrictionStatement
    {M : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] (τ : M ≅ M) (p : rationalPoints M)
    (C : RealCentralizer τ p) (dm : Measure (rationalPoints M)) [dm.IsHaarMeasure]
    (m : OrbitMeasure dm (neutralPoints C.i)) : Prop :=
  let B := rationalTwist τ
  let h := (schemeCentralizer M τ p C.Z C.i C.represents).2.1
  let ν := m.ν.map (cosetOrbit B p h)
  let S := Set.range fun x => B.conj x p
  SigmaFinite ν ∧ (∀ x, MeasurePreserving (B.conj x) ν ν) ∧
    ∀ σ : Measure (rationalPoints M), IsFiniteMeasureOnCompacts σ →
      (∀ x, MeasurePreserving (B.conj x) σ σ) → σ S ≠ 0 →
      IsFiniteMeasureOnCompacts ν ∧ ∃ c : ℝ, 0 < c ∧ ν = ENNReal.ofReal c • σ.restrict S

#check RealOrbitalRestrictionStatement

end Langlands.Stabilization.Local.WeightedReal
