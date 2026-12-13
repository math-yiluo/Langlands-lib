import Langlands.BaseChange.TwistedCharacter.CyclicExtension

/-! # Vanishing on the generator component for a reducible restriction -/

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis

universe uG uV

/-- An irreducible representation of a cyclic semidirect product with admissible but reducible
restriction has zero twisted distribution for the distinguished generator. -/
def CyclicRestrictionVanishing (G : Type uG) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] : Prop :=
  ∀ (d : ℕ) [NeZero d] (ψ : CyclicComponent d →* MulAut G)
    (V : Type uV) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (G ⋊[ψ] CyclicComponent d) V),
    let π : Representation ℂ G V := ρ.comp SemidirectProduct.inl
    ρ.IsIrreducible → ¬π.IsIrreducible → ∀ (hπ : IsAdmissible π)
      (μ : Measure G) [μ.IsHaarMeasure],
      twistedDistribution μ π hπ (ρ (SemidirectProduct.inr (cyclicGenerator d))) = 0

end Langlands.BaseChange
