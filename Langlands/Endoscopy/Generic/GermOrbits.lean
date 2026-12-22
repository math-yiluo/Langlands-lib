import Langlands.Endoscopy.Generic.OrbitScaling

/-! # Assembling the orbit distributions of a character germ -/

namespace Langlands.Endoscopy.Generic
open MulAction MeasureTheory HarmonicAnalysis Tempered
universe g i o

/-- Preserve the distinguished regular distribution and use one lower
representative for each remaining orbit. -/
def GermOrbitsStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {Y : Type} [AddCommGroup Y] [Module F Y] [TopologicalSpace Y] [MulAction G Y]
    {O : Type o} [Fintype O] (x : O → Y) (a₀ : O) (R₀ : Distribution Y)
    (N : Set Y) (d : ℕ) (dim : Y → ℕ),
    (Set.range (fun y : N => orbit G y.val)).Finite →
    (∀ y ∈ N, orbit G y ⊆ N) → (∀ a, x a ∈ N) →
    (∀ a, dim (x a) = d) →
    (∀ y ∈ N, (∀ a, y ∉ orbit G (x a)) → dim y < d) →
    (∀ y ∈ N, OrbitModulus F G y (dim y)) →
    (∀ y ∈ N, ∃ R, QuotientOrbital μ y R) → QuotientOrbital μ (x a₀) R₀ →
    ∀ I : Type i, ∃ (D : CharacterGerm.{i,0,o,0} I Y O) (z : D.K → Y),
      D.dim = d ∧ D.regular a₀ = R₀ ∧ (∀ j, D.lowerDim j = dim (z j)) ∧
      N = (⋃ a, orbit G (x a)) ∪ ⋃ j, orbit G (z j) ∧
      (∀ a j, x a ∉ orbit G (z j)) ∧ (∀ j k, z j ∈ orbit G (z k) → j = k) ∧
      (∀ a, QuotientOrbital μ (x a) (D.regular a)) ∧
      (∀ j, QuotientOrbital μ (z j) (D.lower j)) ∧
      (∀ a, OrbitModulus F G (x a) D.dim) ∧ (∀ j, OrbitModulus F G (z j) (D.lowerDim j))

end Langlands.Endoscopy.Generic
