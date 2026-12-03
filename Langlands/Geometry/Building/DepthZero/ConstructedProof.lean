import Langlands.Geometry.Building.BruhatTitsCompletionCertificateProof
import Langlands.Geometry.Building.DepthZero.ConstructedStatement
import Langlands.Geometry.Building.DepthZero.Proof

/-! # The depth-zero consumer on the descended Bruhat–Tits building -/

universe u

namespace Langlands.Geometry.Building

/-- The valid assignment in the Bruhat–Tits completion certificate satisfies
the depth-zero consumer conclusions on every assigned datum. -/
theorem constructedDepthZeroConsumer : ConstructedDepthZeroConsumerStatement.{u} := by
  obtain ⟨B, hB, hDescent⟩ := bruhatTitsCompletionCertificate.{u}
  refine ⟨B, hB, ?_⟩
  intro F _ _ _ _ G _ hG
  exact ⟨hDescent F G hG,
    depthZeroConsumer F G hG (B.datum F G hG) hB.isAvailableFor.groupAxioms⟩

end Langlands.Geometry.Building
