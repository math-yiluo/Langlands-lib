import Langlands.Endoscopy.SimultaneousTransfer.Centralizer

/-! # Vanishing of orbital integrals by cancellation over the components

An orbital integral over `H\G`, where `H` is a normal subgroup of finite
index in the centralizer, vanishes when the character `ω` is nontrivial on
the full centralizer. -/

noncomputable section

open MeasureTheory Langlands.QuotientIntegration
open Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v

/-- Vanishing of orbital integrals by cancellation over the components.

Let `G` be a locally compact, second countable topological group with a
Haar measure `dg`, acting on `X` by twisted conjugation. Let `p ∈ X` and let
`H` be a normal subgroup of finite index of the full centralizer of `p`,
with an orbit measure `m` (a Haar measure on `H`, which is also right
invariant, and a compatible quotient measure on `H\G`). If the character
`ω` is nontrivial on the full centralizer of `p`, then the orbital integral
`∫_{H\G} ω(x) f(x⁻¹ p x)` vanishes for every function `f` on `X`. -/
def OrbitalCancellationStatement {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {X : Type v} (B : TwistedSpace G X) (p : X)
    {H : Subgroup G} (h : H ≤ B.centralizer p) {dg : Measure G} [dg.IsHaarMeasure]
    (m : OrbitMeasure dg H) (ω : G →* ℂˣ) : Prop :=
  (H.subgroupOf (B.centralizer p)).Normal →
    (H.subgroupOf (B.centralizer p)).FiniteIndex →
    ¬ B.centralizer p ≤ ω.ker → ∀ f : X → ℂ, orbital B p h m ω f = 0

end Langlands.Stabilization.Local.WeightedReal
