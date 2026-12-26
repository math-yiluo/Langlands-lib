import Langlands.Endoscopy.Generic.OrdinaryRows
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Instances.Matrix

/-! # Transporters throughout a matrix exponential chart -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open NormedSpace Generic

universe f m g x

/-- A matrix exponential with invertible value has at most one logarithm given
by a convergent exponential series. Consequently a faithful matrix realization
of a chart identifies all transporters between points of its source. -/
def ExponentialTransportStatement : Prop :=
  ∀ (F : Type f) [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
    [ProperSpace F] (ι : Type m) [Fintype ι] [DecidableEq ι],
    Set.InjOn (exp : Matrix ι ι F → Matrix ι ι F) {z | IsUnit (exp z)} ∧
    ∀ {G : Type g} [Group G] [TopologicalSpace G] {X : Type x} [TopologicalSpace X]
      [MulAction G X] (i : X → Matrix ι ι F) (ρ : G →* Matrix ι ι F)
      (e : OpenPartialHomeomorph X G),
      Function.Injective i → Function.Injective ρ →
      (∀ j v, i (j • v) = ρ j * i v * ρ j⁻¹) →
      (∀ v ∈ e.source, ρ (e v) = exp (i v)) → ConjugacyChart e

end Langlands.Endoscopy.Tempered
