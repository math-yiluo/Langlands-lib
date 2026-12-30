import Langlands.Endoscopy.Rigid.Global.CanonicalClassStatement
import Langlands.Endoscopy.Rigid.Global.CanonicalClassExistence
import Langlands.Endoscopy.Rigid.Global.FiniteTransitionProof
import Langlands.Endoscopy.Rigid.Global.FiniteAdelicComparisonProof
import Langlands.Endoscopy.Rigid.Global.LimOneComparisonProof

/-! # Existence and uniqueness of the canonical global rigid class -/

namespace Langlands.Endoscopy.Rigid.Global

universe u

/-- Kaletha, Proposition 3.5.2. The finite images and the prescribed
adelic image in the inverse-limit complex determine a unique global class. -/
theorem canonicalClassStatement : CanonicalClassStatement.{u} := by
  intro F _ _ ι S hS
  obtain ⟨ξ, hξ⟩ := Tower.exists_canonical_of_comparison finiteTransition
    finiteAdelicComparison limOneSurjectivity hS
  exact ⟨ξ, hξ, fun η hη => hη.unique hS hξ⟩

end Langlands.Endoscopy.Rigid.Global
