import Langlands.Endoscopy.ECR.Relations

namespace Langlands.Endoscopy.ECR

/-- For fixed endoscopic data, ECR2 gives the same product for every pair
of connected tests matching a given supported full test. -/
theorem independenceOfECR2 : IndependenceOfECR2Statement := by
  intro C S P s packet D ecr2 f hf h k hh hk
  exact (ecr2 f hf h hh).trans (ecr2 f hf k hk).symm

end Langlands.Endoscopy.ECR
