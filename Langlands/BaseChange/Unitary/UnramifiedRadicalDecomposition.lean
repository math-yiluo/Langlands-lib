import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility

/-! # Integral factorization of relative unipotent radicals -/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

/-- Levi retraction at a simple wall and the root group inclusions for a length increase. -/
def UnramifiedRadicalDecomposition {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
    [IsNonarchimedeanLocalField k] {G : Type u} [Group G] [TopologicalSpace G]
    {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    (M : RationalBorelModel k B) (_ : RationalRootModel M R) : Prop :=
  (B.borel.U ⊓ B.opposite = ⊥) ∧
  ∀ i ∈ R.simple, ∀ s : B.WeylRepresentative, s.classOf = R.reflection i →
    (∃ ρ : B.borel.U →* B.intertwiningRadical s, Continuous ρ ∧
      (∀ x : B.intertwiningRadical s, (ρ ⟨x, x.property.1⟩ : G) = x) ∧
      (∀ u : B.borel.U, ρ u = 1 ↔ (s.element : G)⁻¹ * u * s.element ∈ B.borel.U) ∧
      (∀ u : B.borel.U, (u : G) ∈ B.level.subgroup → (ρ u : G) ∈ B.level.subgroup)) ∧
    ∀ v : B.WeylRepresentative, i ∉ R.inversions v.classOf⁻¹ →
      (∀ x ∈ B.intertwiningRadical s,
        ((s.element : G) * v.element)⁻¹ * x * ((s.element : G) * v.element) ∈ B.opposite) ∧
      (∀ y ∈ B.intertwiningRadical v, (s.element : G) * y * (s.element : G)⁻¹ ∈ B.borel.U)

end Langlands.BaseChange.Unitary.PrincipalSeries
