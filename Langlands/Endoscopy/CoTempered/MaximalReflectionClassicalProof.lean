import Langlands.Endoscopy.CoTempered.MaximalReflection
import Langlands.Endoscopy.CoTempered.MaximalReflectionProof

namespace Langlands.Endoscopy.CoTempered.MaximalReflection

universe u v

/-- The statement with the classical maximal normalizer is the case
`r(s) = (x.step 1 one_ne_zero).normalizer s` of the general statement. -/
theorem of_general (h : MaximalReflectionGeneral.MaximalReflectionGeneralStatement.{u, v}) :
    MaximalReflectionStatement.{u, v} := by
  intro G _ _ _ _ _ _ V _ _ D K ν ls ε hw π a b _ μ x e S A R R'
  exact h D K ν ls ε hw π a b μ _ e S A R R'

/-- `MaximalReflectionStatement`, the case of the normalizer of a classical maximal
step. -/
theorem maximalReflection : MaximalReflectionStatement.{u, v} :=
  of_general maximalReflectionGeneral.{u, v}

end Langlands.Endoscopy.CoTempered.MaximalReflection
