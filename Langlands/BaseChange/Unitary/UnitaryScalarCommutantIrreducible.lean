import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility

/-! # Unitary principal series with scalar commuting algebra -/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- For a Borel pair of an unramified group, a unitary unramified principal series whose
equivariant endomorphisms are all scalar is irreducible. -/
def UnitaryScalarCommutantIrreducible (_ : RationalBorelModel k B) : Prop :=
  ∀ χ : B.UnramifiedCharacter, χ.IsUnitary →
    (∀ A : Endomorphism χ, ∃ z : ℂ, A = z • Representation.IntertwiningMap.id _) →
      (B.principalSeries χ).IsIrreducible

end Langlands.BaseChange.Unitary.PrincipalSeries
