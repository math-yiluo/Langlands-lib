import Langlands.GroupScheme.Loop.ReductiveLinearEmbedding
import Langlands.GroupScheme.Loop.ReductiveQuotient
import Langlands.GroupScheme.Loop.HomogeneousImmersion
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.TorsorTwistProof

/-! # Closed linear embedding of the affine Grassmannian of a reductive group -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.Loop

/-- The linear embedding with affine quotient induces a closed immersion of
Grassmannians on every affine test. -/
theorem reductiveLinearClosedEmbedding : ReductiveLinearClosedEmbeddingStatement.{u} := by
  intro K _ G hG
  obtain ⟨r, ρ, hρ, Q, hQ⟩ := reductiveQuotient K hG
  let J := GeneralLinear.groupScheme (Fin r) (CommRingCat.of (PowerSeries K))
  let := hG.isAffineHom
  let := hG.smooth
  let : IsAffineHom J.X.hom := GeneralLinear.isAffineHom_groupScheme (Fin r) _
  let : Smooth J.X.hom := GeneralLinear.smoothStatement (Fin r) _
  let := hρ.mono_overHom
  have : IsAffine Q.scheme.left := isAffine_of_isAffineHom Q.scheme.hom
  exact ⟨r, _, mapGroupOfTwists_isClosedImmersionOnAffines_of_affine
    (k := CommRingCat.of K) FppfTorsor.twistedTorsorStatement Q⟩

end Langlands.GroupScheme.Loop
