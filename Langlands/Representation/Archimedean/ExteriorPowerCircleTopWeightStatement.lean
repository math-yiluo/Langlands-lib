import Langlands.Representation.Archimedean.ExteriorPowerCircleWeights

open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Archimedean

universe u v

/-- In an exterior power, the sum of all positive basis weights is attained
by taking every positive-weight vector and filling the remaining places with
zero-weight vectors. -/
def ExteriorPowerCircleTopWeightStatement : Prop :=
  ∀ {ι : Type u} [Fintype ι] [LinearOrder ι]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (α : Circle → Module.End ℂ V) (b : Module.Basis ι ℂ V) (w : ι → ℤ),
    (∀ i, b i ∈ circleWeightSpace α (w i)) →
    ∀ q : ℕ,
      let p := positiveWeightIndices w
      let z := Finset.univ.filter fun i => w i = 0
      let W := circleWeightSpace (fun t => exteriorPower.map q (α t)) (∑ i ∈ p, w i)
      W = Submodule.span ℂ (b.exteriorPower q '' {s | p ⊆ s.val ∧ s.val ⊆ p ∪ z}) ∧
      Module.finrank ℂ W = if p.card ≤ q then z.card.choose (q - p.card) else 0

end Langlands.Archimedean
