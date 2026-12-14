import Langlands.BaseChange.Unitary.UnramifiedUniformCommutingAlgebraSpanReductionProof
import Langlands.BaseChange.Unitary.RationalBorelModelWeylFiniteProof
import Langlands.BaseChange.Unitary.UnramifiedUniformSelfIntertwinerOneProof
import Langlands.BaseChange.Unitary.UnramifiedUniformSelfIntertwinerCocycleProof
import Langlands.BaseChange.Unitary.UnramifiedUniformFixedVectorFourierImageProof

/-! # Proof of Harish-Chandra's commuting algebra theorem for unitary unramified principal series
-/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- For a unitary unramified character, the uniformly normalized self-intertwiners indexed by
its Weyl stabilizer span the commuting algebra of the unramified principal series. -/
theorem unramifiedUniformCommutingAlgebraSpan (M : RationalBorelModel k B)
    (RM : RationalRootModel M R) :
    UnramifiedUniformCommutingAlgebraSpan R M RM :=
  unramifiedUniformCommutingAlgebraSpanReduction R M RM
    (unramifiedUniformSelfIntertwinerCocycle R M RM)
    (unramifiedUniformFixedVectorFourierImage R M RM)
    (rationalBorelModelWeylFinite R M RM) (unramifiedUniformSelfIntertwinerOne R M RM)

end Langlands.BaseChange.Unitary.PrincipalSeries
