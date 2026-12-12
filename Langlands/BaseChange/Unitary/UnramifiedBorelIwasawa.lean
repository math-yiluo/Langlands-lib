import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility

/-! # The Iwasawa decomposition for a Borel pair with a reductive integral model -/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

/-- Iwasawa decomposition `G = P K` for a Borel pair realized by a reductive integral model:
every element of `G` is a product of an element of the Borel subgroup `B.borel.P` and an
element of the level `B.level`, the image of the integral points of the model. -/
def UnramifiedBorelIwasawaDecomposition {k : Type u} [Field k] [TopologicalSpace k]
    [ValuativeRel k] [IsNonarchimedeanLocalField k] {G : Type u} [Group G] [TopologicalSpace G]
    {B : BorelData G} (_ : RationalBorelModel k B) : Prop :=
  ∀ g : G, ∃ p ∈ B.borel.P, ∃ κ ∈ B.level.subgroup, p * κ = g

end Langlands.BaseChange.Unitary.PrincipalSeries
