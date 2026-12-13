import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility
import Langlands.BaseChange.Unitary.PrincipalSeriesRadicalHaar

/-! # Integral balls in a simple relative root group -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

attribute [local instance] subgroupMeasurableSpace

/-- The nonnegative Iwasawa height on a simple root group, with volumes of its sublevel sets
for the measure giving the integral subgroup mass one. -/
def UnramifiedSimpleRootBalls {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
    [IsNonarchimedeanLocalField k] {G : Type u} [Group G] [TopologicalSpace G]
    {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    (M : RationalBorelModel k B) (_ : RationalRootModel M R) : Prop :=
  ∀ i ∈ R.simple, ∀ n : B.WeylRepresentative, n.classOf = R.reflection i →
    ∃ d : B.intertwiningRadical n → ℕ,
      (∀ x : B.intertwiningRadical n, ∃ p : B.borel.P, ∃ κ : B.level.subgroup,
        (n.element : G)⁻¹ * (x : G) = (p : G) * κ ∧
        T.valuation (B.borel.projection p) = Multiplicative.ofAdd (d x • R.coroot i)) ∧
      ∀ m : ℕ, MeasurableSet {x | d x ≤ m} ∧
        levelHaarOn B.level _ (B.isClosed_intertwiningRadical n) {x | d x ≤ m} =
          ((R.kind i).qRoot T.q : ℝ≥0∞) ^ m * ((R.kind i).qHalf T.q : ℝ≥0∞) ^ (m / 2)

end Langlands.BaseChange.Unitary.PrincipalSeries
