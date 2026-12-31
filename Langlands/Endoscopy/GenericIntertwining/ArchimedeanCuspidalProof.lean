import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDerivedJacquetConvergence
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDerivedJacquetProof
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalNonvanishingProof

/-! # Entire nonvanishing Jacquet families for discrete series data -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

universe u v b

/-- Wallach, *Real Reductive Groups II*, Theorem 15.4.1, for a fixed nonzero
smooth Whittaker functional on the inducing representation. -/
theorem cuspidalJacquetExistence : CuspidalJacquetExistence.{u,v,b} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ _ R B P U c χ σ ω hc hP hσ hd hω
  obtain ⟨t, ht⟩ := derivedJacquetConvergence B P c χ σ ω hc hσ hω
  obtain ⟨Ω, hΩ⟩ := derivedJacquetContinuation B P c χ σ ω t hc hσ hω ht
  exact ⟨Ω, hΩ, cuspidalJacquetNonvanishing B P c χ σ ω Ω hc hP hσ hd hω hΩ⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
