import Langlands.Endoscopy.SimultaneousTransfer.Centralizer
import Langlands.Analysis.ManifoldTestDistribution

/-! # Detection of orbital integrals by smooth tests near the point

On a finite dimensional real manifold, an orbital integral whose character
is trivial on the full centralizer, at a point with locally closed class, is
nonzero on some smooth compactly supported test supported in any given
neighbourhood of the point. -/

noncomputable section

open MeasureTheory Langlands.QuotientIntegration Langlands.Analysis
open Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open scoped Topology Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w

/-- Detection of orbital integrals by smooth tests near the point.

Let `G` be a locally compact, second countable group acting by twisted
conjugation on a Hausdorff smooth manifold `X` modelled on a finite
dimensional real vector space `E`. Let `p ∈ X` have a locally closed
conjugacy class, let `H` be a subgroup of the centralizer of `p` with an
orbit measure `m`, and let `ω` be a continuous character trivial on the full
centralizer of `p`. Assume that the orbital integrand of every smooth
compactly supported test is integrable.

Then every neighbourhood `U` of `p` contains the support of a smooth
compactly supported test `f` with `orbital B p h m ω f ≠ 0`. -/
def ManifoldOrbitalDetectionStatement (E : Type w) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {X : Type v} [TopologicalSpace X] [T2Space X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ((⊤ : ℕ∞) : WithTop ℕ∞) X]
    (B : TwistedSpace G X) (p : X)
    {H : Subgroup G} (h : H ≤ B.centralizer p) {dg : Measure G} (m : OrbitMeasure dg H)
    (ω : G →* ℂˣ) : Prop :=
  B.IsTopological → Continuous (fun x : G => (ω x : ℂ)) →
    IsLocallyClosed {q : X | B.IsConjugate ⊤ p q} → B.centralizer p ≤ ω.ker →
    (∀ f : ManifoldTestFunction 𝓘(ℝ, E) X, Integrable (weightedOrbit B p h ω f) m.ν) →
    ∀ U ∈ 𝓝 p, ∃ f : ManifoldTestFunction 𝓘(ℝ, E) X,
      Function.support (f : X → ℂ) ⊆ U ∧ orbital B p h m ω f ≠ 0

end Langlands.Stabilization.Local.WeightedReal
