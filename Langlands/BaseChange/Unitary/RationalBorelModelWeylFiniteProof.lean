import Langlands.BaseChange.Unitary.RationalBorelModelWeylFinite
import Langlands.BaseChange.Unitary.RationalRelativeWeylCoordinates
import Langlands.GroupScheme.Rational.ReductiveWeylFaithfulness

/-! # Finiteness of the point Weyl group via the maximal split torus -/

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)

/-- Transport finiteness of the relative Weyl group along the root model's
identification of the two normalizer quotients. -/
theorem rationalBorelModelWeylFinite (M : RationalBorelModel k B)
    (RM : RationalRootModel M R) : RationalBorelModelWeylFinite R M RM := by
  have := M.reductive.finite_relativeWeylGroup RM.splitInclusion
    RM.isMaximalSplitTorus_splitInclusion
  exact Finite.of_surjective RM.relativeWeylEquiv RM.relativeWeylEquiv.surjective

end Langlands.BaseChange.Unitary.PrincipalSeries
