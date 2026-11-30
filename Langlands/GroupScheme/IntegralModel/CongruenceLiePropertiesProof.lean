import Langlands.GroupScheme.IntegralModel.CongruenceLieInjectivityProof
import Langlands.GroupScheme.IntegralModel.CongruenceLieSurjectivityProof
import Langlands.GroupScheme.IntegralModel.CongruenceLieFunctorialityProof
import Langlands.GroupScheme.IntegralModel.CongruenceLieAdjointEquivarianceProof
import Langlands.GroupScheme.IntegralModel.CongruenceModelLieLatticeProof

/-! # The congruence–Lie properties of KP Proposition A.5.19 and Lemma A.5.13(4) -/

universe u

namespace Langlands.GroupScheme.IntegralModel

/-- The injectivity, Henselian surjectivity, functoriality and adjoint equivariance of the
congruence–Lie homomorphism (KP Proposition A.5.19), together with the Lie lattice of the
congruence model (KP Lemma A.5.13(4)). -/
theorem congruenceLieProperties : CongruenceLiePropertiesStatement.{u} :=
  ⟨congruenceLieInjectivity, congruenceLieSurjectivity, congruenceLieFunctoriality,
    congruenceLieAdjointEquivariance, congruenceModelLieLattice⟩

end Langlands.GroupScheme.IntegralModel
