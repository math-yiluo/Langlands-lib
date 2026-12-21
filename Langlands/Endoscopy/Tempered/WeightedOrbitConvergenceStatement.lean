import Langlands.Endoscopy.Tempered.OrbitConvergenceStatement
import Langlands.HarmonicAnalysis.LinearHaarScaling

/-! # Absolute convergence of orbital integrals from a weighted linear subspace -/

noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Tempered
open MeasureTheory MeasureTheory.Measure MulAction QuotientIntegration HarmonicAnalysis ActionOrbital

universe g y f v

/-- A cocompact subgroup acts linearly on a closed embedded vector space.
If a continuous weight corrects the determinant to the modular character and
is positive somewhere on an open piece mapping into the orbit, then the orbit
defines a distribution. -/
def WeightedOrbitConvergenceStatement : Prop :=
  ∀ (G : Type g) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {X : Type y} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] (x : X) (P : Subgroup G),
    IsClosed (P : Set G) → ∀ [LocallyCompactSpace P] [CompactSpace (LeftQuotient P)]
    {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [TopologicalSpace V]
    [IsModuleTopology F V] (i : V → X), Topology.IsClosedEmbedding i →
    ∀ (w : V → ℝ≥0), Continuous w →
    (∃ v : V, 0 < w v ∧ ∀ᶠ u in 𝓝 v, i u ∈ orbit G x) →
    (∀ p : P, ∃ T : V ≃ₗ[F] V, (∀ z, i (T z) = p.val • i z) ∧
      ∀ z, modularCharacter p * w z = distribHaarChar F (LinearEquiv.det T) * w (T z)) →
    let H := stabilizer G x
    ∀ [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
      [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
      (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
      (dh : Measure H) [dh.IsHaarMeasure] [dh.IsMulRightInvariant]
      (ν : Measure (LeftQuotient H)), IsCompatible H dg dh ν →
      (∀ f : SchwartzBruhat X, Integrable (orbitFunction G x f) ν) ∧
      ∃ D : Distribution X, ∀ f : SchwartzBruhat X, D f = orbitalIntegral G x ν f

end Langlands.Endoscopy.Tempered
