import Langlands.Endoscopy.ActionOrbital
import Langlands.HarmonicAnalysis.Distribution.Basic
import Mathlib.MeasureTheory.Group.ModularCharacter

/-! # Absolute convergence from a relatively invariant orbital measure -/

noncomputable section
open scoped ENNReal
namespace Langlands.Endoscopy.Tempered
open MeasureTheory MeasureTheory.Measure MulAction QuotientIntegration HarmonicAnalysis ActionOrbital

universe g y

/-- A locally finite measure carried by the orbit and transforming by the
modular character of a cocompact subgroup suffices for absolute convergence. -/
def OrbitConvergenceStatement : Prop :=
  ∀ (G : Type g) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {X : Type y} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] (x : X) (P : Subgroup G),
    IsClosed (P : Set G) → ∀ [LocallyCompactSpace P] [CompactSpace (LeftQuotient P)]
    [MeasurableSpace P] [BorelSpace P] (σ : Measure X) [IsFiniteMeasureOnCompacts σ],
    σ ≠ 0 → (∀ᵐ y ∂σ, y ∈ orbit G x) →
    (∀ p : P, σ.map (fun y => (p.val)⁻¹ • y) = (modularCharacter p : ℝ≥0∞) • σ) →
    let H := stabilizer G x
    ∀ [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
      [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
      (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
      (dh : Measure H) [dh.IsHaarMeasure] [dh.IsMulRightInvariant]
      (ν : Measure (LeftQuotient H)), IsCompatible H dg dh ν →
      (∀ f : SchwartzBruhat X, Integrable (orbitFunction G x f) ν) ∧
      ∃ D : Distribution X, ∀ f : SchwartzBruhat X, D f = orbitalIntegral G x ν f

end Langlands.Endoscopy.Tempered
