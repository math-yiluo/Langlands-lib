import Langlands.Endoscopy.SimultaneousTransfer.Centralizer

/-! # Positivity of orbital integrals of nonnegative bumps

An orbital integral with a character `ω` that is trivial on the full
centralizer has positive real part on every nonnegative continuous function
that is supported close enough to the point and does not vanish there. So
the orbital integral is detected by tests supported near its point. -/

noncomputable section

open MeasureTheory Langlands.QuotientIntegration
open Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open scoped Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v

/-- Positivity of orbital integrals near the point.

Let `G` be a locally compact, second countable group acting on a locally
compact Hausdorff space `X` by twisted conjugation, and let `p ∈ X` have a
locally closed conjugacy class. Let `H` be a subgroup of the centralizer of
`p` with an orbit measure `m`, and let `ω` be a continuous character that is
trivial on the full centralizer of `p`.

Then some neighbourhood `W` of `p` has the following property. Let `f` be a
continuous function with real nonnegative values, support in `W`, and
`f p ≠ 0`, whose orbital integrand is integrable. Then the orbital integral
`∫_{H\G} ω(x) f(x⁻¹ p x) dν` has positive real part. -/
def OrbitalPositivityStatement {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {X : Type v} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] (B : TwistedSpace G X) (p : X) {H : Subgroup G}
    (h : H ≤ B.centralizer p) {dg : Measure G} (m : OrbitMeasure dg H) (ω : G →* ℂˣ) :
    Prop :=
  B.IsTopological → Continuous (fun x : G => (ω x : ℂ)) →
    IsLocallyClosed {q : X | B.IsConjugate ⊤ p q} → B.centralizer p ≤ ω.ker →
    ∃ W ∈ 𝓝 p, ∀ f : X → ℂ, Continuous f → (∀ q : X, (f q).im = 0 ∧ 0 ≤ (f q).re) →
      Function.support f ⊆ W → f p ≠ 0 →
      Integrable (weightedOrbit B p h ω f) m.ν → 0 < (orbital B p h m ω f).re

end Langlands.Stabilization.Local.WeightedReal
