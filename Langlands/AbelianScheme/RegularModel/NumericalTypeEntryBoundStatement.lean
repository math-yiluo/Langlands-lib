import Langlands.AbelianScheme.RegularModel.NumericalType

/-! # Bounds for multiplicities and intersections of minimal numerical types -/

namespace Langlands.AbelianScheme

/-- In a minimal numerical type of positive genus `g`, the vertex multiplicities and
absolute values of intersection entries are bounded by `768 * g`. In genus one this
assumes a vertex with multiplicity and constant-field degree one. -/
def NumericalTypeEntryBoundStatement : Prop :=
  ∀ (T : NumericalType) (g : ℕ),
    0 < g → T.IsMinimal → T.HasGenus (g : ℤ) →
    (g = 1 → ∃ j, T.multiplicity j = 1 ∧ T.constantDegree j = 1) →
      (∀ i, T.multiplicity i ≤ 768 * (g : ℤ)) ∧
      (∀ i j, |T.intersection i j| ≤ 768 * (g : ℤ))

end Langlands.AbelianScheme
