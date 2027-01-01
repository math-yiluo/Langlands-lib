import Langlands.Stabilization.Conventions.Hyperspecial

/-! # Existence of reductive models of unramified groups -/

open AlgebraicGeometry Langlands.GroupScheme
open scoped ValuativeRel

set_option autoImplicit false

namespace Langlands.Stabilization.Conventions

/-- An unramified group over a nonarchimedean local field has a reductive
model over its valuation ring. -/
def UnramifiedModelStatement : Prop :=
  ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (G : GroupScheme (Spec (CommRingCat.of K))),
    groupUnramified G → ∃ M : IntegralModel ↥𝒪[K] K G, IsReductive M.group

end Langlands.Stabilization.Conventions
