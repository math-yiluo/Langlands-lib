import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedCocycleProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedCocycleReduction

/-!
# Proof of the restricted archimedean normalized cocycle

Mœglin–Waldspurger (1989), §I.1 (1), along continuous restrictions of the parameter, for
`GL_N(ℝ)` and `GL_N(ℂ)`: the reduction `restrictedCocycle_of_normalizedCocycle` applied to
the full cocycle `normalizedCocycle`. See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- The cleared cocycle identity for compatible restricted presentations over `ℝ` and `ℂ`,
at every parameter of the restriction. -/
theorem restrictedCocycle : RestrictedCocycleStatement :=
  restrictedCocycle_of_normalizedCocycle normalizedCocycle

end Langlands.NormalizedIntertwining.Archimedean
