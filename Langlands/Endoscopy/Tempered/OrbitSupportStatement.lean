import Langlands.Endoscopy.ActionOrbital
import Langlands.HarmonicAnalysis.Distribution.TopologicalSupport

/-! # Invariance, support and local tests for a convergent orbital integral -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory MeasureTheory.Measure MulAction QuotientIntegration ActionOrbital
  HarmonicAnalysis HarmonicAnalysis.Distribution

universe g y

/-- An orbital integral for a compatible quotient measure is invariant and
has the orbit closure as support. Every neighborhood of a point on the
orbit contains the support of a test of orbital integral one. -/
def OrbitSupportStatement : Prop :=
  ∀ (G : Type g) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    {X : Type y} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] (x : X),
    let H := stabilizer G x
    ∀ [MeasurableSpace H] [MeasurableMul H]
      [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
      (dg : Measure G) (dh : Measure H) [dh.IsMulRightInvariant]
      (ν : Measure (LeftQuotient H)), IsCompatible H dg dh ν →
      (∀ f : SchwartzBruhat X, Integrable (orbitFunction G x f) ν) →
      ∀ D : Distribution X, (∀ f : SchwartzBruhat X, D f = orbitalIntegral G x ν f) →
        IsFiniteMeasureOnCompacts (ν.map (orbitFunction G x id)) ∧
        (∀ g : G, pushforward (Homeomorph.smul g) D = D) ∧
        D ∈ supportedOn (closure (orbit G x)) ∧ D.support = closure (orbit G x) ∧
        ∀ y ∈ orbit G x, ∀ U ∈ 𝓝 y, ∃ f : SchwartzBruhat X,
          D f = 1 ∧ Function.support f ⊆ U

end Langlands.Endoscopy.Tempered
