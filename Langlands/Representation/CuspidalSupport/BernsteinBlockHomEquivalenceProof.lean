import Langlands.Representation.CuspidalSupport.BernsteinBlockHomEquivalenceReduction
import Langlands.Representation.CuspidalSupport.BernsteinInducedProgeneratorProof

/-! # Renard VI.10.2: the module category of a Bernstein block -/

namespace Langlands.CuspidalSupport

universe u v

/-- The module-valued Hom functor from the induced Bernstein progenerator is an equivalence. -/
theorem bernsteinBlockHomEquivalence : BernsteinBlockHomEquivalenceStatement.{u, v} :=
  bernsteinBlockHomEquivalence_of_inducedProgenerator bernsteinInducedProgeneratorTheorem

end Langlands.CuspidalSupport
