import Langlands.Geometry.Analytic.RestrictionSiteMorphismReduction
import Langlands.Geometry.Analytic.EquivariantQuasiEtalePullbacksProof
import Langlands.Geometry.Analytic.EquivariantSitePullbacksReduction
import Langlands.Geometry.Analytic.LocalizedEtalePullbackProof
import Langlands.Geometry.Analytic.FullRecognitionEtaleRightCancellationProof

/-! # Restriction of the group gives morphisms of sites `X(H)_qét → X(G)_qét`: proof -/

universe u v z z'

namespace Langlands.Analytic.SaturatedAtlasPresentation

/-- **Restriction morphisms of equivariant sites** (Berkovich 1996, §1.2). For a continuous
homomorphism `f : H → G` and a `G`-space `X`, restriction `U(G) ↦ U(H)` from `Qét(X(G))` to
`Qét(X(H))` and from `Ét(X(G))` to `Ét(X(H))` is representably flat and continuous. The fibre
products of both sites are computed on underlying analytic spaces: in `Qét(X(G))` by
`equivariantQuasiEtalePullbacks`, in `Ét(X(G))` from étale base change in the localized analytic
category and strong étale right cancellation. -/
theorem restrictionSiteMorphism : RestrictionSiteMorphismStatement.{u, v, z, z'} :=
  restrictionSiteMorphism_of_equivariantPullbacks equivariantQuasiEtalePullbacks
    (equivariantEtalePullbacks_of_localizedPullback
      (fun _ _ _ _ => localizedEtalePullbackBaseChange)
      (fun K _ _ _ => AffinoidAtlasPresentation.StrongHom.etaleRightCancellation K))

end Langlands.Analytic.SaturatedAtlasPresentation
