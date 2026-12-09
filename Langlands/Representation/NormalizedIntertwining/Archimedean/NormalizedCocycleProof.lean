import Langlands.Representation.NormalizedIntertwining.Archimedean.Cocycle
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealLeviCocycle
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexLeviCocycle

/-!
# Proof of the archimedean normalized cocycle relation

Mœglin–Waldspurger (1989), §I.1 (1), for `GL_N(ℝ)` and `GL_N(ℂ)`: the real conjunct is
`realNormalizedCocycleFor` and the complex conjunct is `complexNormalizedCocycleFor`.
See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- MW §I.1 (1) for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
theorem normalizedCocycle : NormalizedCocycleStatement :=
  ⟨realNormalizedCocycleFor, complexNormalizedCocycleFor⟩

end Langlands.NormalizedIntertwining.Archimedean
