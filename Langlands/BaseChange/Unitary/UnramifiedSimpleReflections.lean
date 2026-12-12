import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility

/-! # Simple reflections in unramified coordinates -/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)

/-- The inversion, descent and conjugacy properties for the nonmultipliable positive roots. -/
def UnramifiedSimpleReflections (M : RationalBorelModel k B) (_ : RationalRootModel M R) : Prop :=
  (∀ i ∈ R.simple, R.inversions (R.reflection i) = {i}) ∧
  (∀ w : B.W, w ≠ 1 → ∃ i ∈ R.simple, i ∈ R.inversions w) ∧
  ∀ i, ∃ j ∈ R.simple, ∃ w : B.W,
    (∀ τ, R.root j ((R.action w (Multiplicative.ofAdd τ)).toAdd) = R.root i τ) ∧
    R.action w (Multiplicative.ofAdd (R.coroot i)) = Multiplicative.ofAdd (R.coroot j) ∧
    w * R.reflection i * w⁻¹ = R.reflection j

end Langlands.BaseChange.Unitary.PrincipalSeries
