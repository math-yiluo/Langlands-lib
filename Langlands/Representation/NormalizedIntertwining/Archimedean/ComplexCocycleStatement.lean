import Langlands.Representation.NormalizedIntertwining.Archimedean.Cocycle

/-!
# The cocycle relation of the normalized intertwining operators over `ℂ`

Mœglin–Waldspurger (1989), §I.1 (1), p. 607, for `F = ℂ`: the complex conjunct of
`NormalizedCocycleStatement`. See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- MW §I.1 (1) for `GL_N(ℂ)`: for irreducible admissible blocks and presentations `P₁` of
`N(σ, π, ·)`, `Q` of `N(σ', σπ, ·)` and `P₃` of `N(σ'σ, π, ·)`, all for `ψ_a`, the cleared
composition identity holds at every `s`. -/
def ComplexNormalizedCocycleStatement : Prop :=
  NormalizedCocycleFor ℂ complexParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
