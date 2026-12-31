import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalContinuationStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDerivedJacquetConvergence
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDerivedJacquetProof

/-! # Holomorphic continuation of the cuspidal Jacquet integral -/

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

universe u v b

/-- The continuation assertion of Wallach, *Real Reductive Groups II*, Theorem 15.4.1. -/
theorem cuspidalJacquetContinuation : CuspidalJacquetContinuation.{u,v,b} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ _ R B P U c χ σ ω hc _ hu _ hw _
  obtain ⟨t, ht⟩ := derivedJacquetConvergence B P c χ σ ω hc hu hw
  exact derivedJacquetContinuation B P c χ σ ω t hc hu hw ht

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
