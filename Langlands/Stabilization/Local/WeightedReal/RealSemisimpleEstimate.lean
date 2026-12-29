import Langlands.Stabilization.Local.WeightedReal.RealOrbitalPairing

/-! # Absolute estimates for semisimple real twisted orbits -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open Langlands.GroupScheme Langlands.Endoscopy Langlands.GMFamily SimultaneousTransfer
open Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Compact support bounds in the Levi and, for equisingular points, in the ambient group. -/
def RealSemisimpleEstimateStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} [MeasurableSpace E] [BorelSpace E]
    (X : RealJData D R a) (p : rationalPoints M) : Prop :=
  let O := cosetOrbit (rationalTwist τ) p (X.neutral_le p)
  let Y := cosetOrbit (rationalTwist θ) (D.point p) (D.stabilizer_le (X.C p))
  (TwistedSemisimple τ p →
    ∀ (dq : Measure (LeftQuotient (X.neutral p))) [IsFiniteMeasureOnCompacts dq],
      IsFiniteMeasureOnCompacts (dq.map O) ∧
      ∀ w : rationalPoints M →* ℂˣ, Continuous (fun x => (w x : ℂ)) →
        ∀ K : Set (rationalPoints M), IsCompact K → ∃ c : ℝ, 0 ≤ c ∧
          ∀ (f : rationalPoints M → ℂ) (b : ℝ), Continuous f → tsupport f ⊆ K →
            (∀ x, ‖f x‖ ≤ b) →
            let d := weightedOrbit (rationalTwist τ) p (X.neutral_le p) w f
            Integrable d dq ∧ (∫ q, ‖d q‖ ∂dq) ≤ c * b) ∧
  (Equisingular D (X.C p) → TwistedSemisimple θ (D.point p) →
    IsProperMap Y ∧
    ∀ (ν : Measure (LeftQuotient (D.stabilizer (X.C p)))) [IsFiniteMeasureOnCompacts ν],
      IsFiniteMeasureOnCompacts (ν.map Y) ∧
      ∀ w : rationalPoints G →* ℂˣ, Continuous (fun x => (w x : ℂ)) →
        ∀ K : Set (rationalPoints G), IsCompact K → ∃ c : ℝ, 0 ≤ c ∧
          ∀ (f : rationalPoints G → ℂ) (b : ℝ), Continuous f → tsupport f ⊆ K →
            (∀ x, ‖f x‖ ≤ b) →
            let d := equisingularDensity X.A volume (X.C p) w f
            Integrable d ν ∧ (∫ q, ‖d q‖ ∂ν) ≤ c * b)

#check RealSemisimpleEstimateStatement

end Langlands.Stabilization.Local.WeightedReal
