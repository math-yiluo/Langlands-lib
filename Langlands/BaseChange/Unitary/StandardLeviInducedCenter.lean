import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility

/-! # Standard Levis of groups with induced centre -/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}

/-- A standard Levi of an unramified group with induced centre has induced centre. -/
def StandardLeviInducedCenter (M : RationalBorelModel k B) : Prop :=
  M.HasInducedCenter →
    ∀ (L : Type u) [Group L] [TopologicalSpace L] (BL : BorelData L)
      (ML : RationalBorelModel k BL), IsStandardLeviModel M ML → ML.HasInducedCenter

end Langlands.BaseChange.Unitary.PrincipalSeries
