import Langlands.BaseChange.Unitary.UnramifiedUniformFixedVectorFourierImageReductionProof
import Langlands.BaseChange.Unitary.UnramifiedBorelIwasawaProof
import Langlands.BaseChange.Unitary.UnramifiedHyperspecialChamberProof
import Langlands.BaseChange.Unitary.UnramifiedGenericMultiplicityOneProof
import Langlands.BaseChange.Unitary.UnramifiedIntertwiningGroupoidReductionProof
import Langlands.BaseChange.Unitary.UnramifiedPolynomialFromBalls

/-! # The Fourier image on fixed vectors of unitary unramified principal series -/

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- On an open subgroup's fixed space in the level, the action of the group algebra
realizes each endomorphism commuting with the uniform stabilizer operators. -/
theorem unramifiedUniformFixedVectorFourierImage (M : RationalBorelModel k B)
    (RM : RationalRootModel M R) :
    UnramifiedUniformFixedVectorFourierImage R M RM := by
  have hI := unramifiedBorelIwasawaDecomposition M
  have hC := unramifiedHyperspecialChamber R M RM
  have hP := unramifiedPolynomialIntertwining R M RM
  have hG := unramifiedIntertwiningGroupoidReduction R M RM hI hC
    (unramifiedGenericMultiplicityOne R M RM) hP
  exact unramifiedUniformFixedVectorFourierImageReduction R M RM hI hC hP hG

end Langlands.BaseChange.Unitary.PrincipalSeries
