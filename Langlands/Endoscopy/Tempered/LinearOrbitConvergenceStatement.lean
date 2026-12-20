import Langlands.Endoscopy.Tempered.OrbitConvergenceStatement
import Langlands.HarmonicAnalysis.LinearHaarScaling

/-! # Absolute convergence of orbital integrals from a linear subspace -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory MeasureTheory.Measure MulAction QuotientIntegration HarmonicAnalysis ActionOrbital

universe g y f v

/-- A cocompact subgroup acts linearly on a closed embedded vector space.
If the absolute determinant is its modular character and an open piece maps
into the orbit, the orbit defines a distribution. -/
def LinearOrbitConvergenceStatement : Prop :=
  ∀ (G : Type g) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {X : Type y} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] (x : X) (P : Subgroup G),
    IsClosed (P : Set G) → ∀ [LocallyCompactSpace P] [CompactSpace (LeftQuotient P)]
    {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [TopologicalSpace V]
    [IsModuleTopology F V] (i : V → X), Topology.IsClosedEmbedding i →
    (∃ v : V, ∀ᶠ w in 𝓝 v, i w ∈ orbit G x) →
    (∀ p : P, ∃ T : V ≃ₗ[F] V, (∀ w, i (T w) = p.val • i w) ∧
      modularCharacter p = distribHaarChar F (LinearEquiv.det T)) →
    let H := stabilizer G x
    ∀ [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
      [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
      (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
      (dh : Measure H) [dh.IsHaarMeasure] [dh.IsMulRightInvariant]
      (ν : Measure (LeftQuotient H)), IsCompatible H dg dh ν →
      (∀ f : SchwartzBruhat X, Integrable (orbitFunction G x f) ν) ∧
      ∃ D : Distribution X, ∀ f : SchwartzBruhat X, D f = orbitalIntegral G x ν f

end Langlands.Endoscopy.Tempered
