# Proof of the cocycle relation of the archimedean normalized intertwining operators

## Result

`normalizedCocycle : NormalizedCocycleStatement` proves Mœglin–Waldspurger (1989), §I.1 (1),
for `GL_N(ℝ)` and for `GL_N(ℂ)`. For irreducible admissible blocks `π` and normalized
presentations `P₁` of `N(σ, π, ·)`, `Q` of `N(σ', σπ, ·)` and `P₃` of `N(σ'σ, π, ·)`, all for
`ψ_a`, the composition identity `N(σ', σπ, σs) N(σ, π, s) = N(σ'σ, π, s)` holds with
denominators cleared, at every `s`. The statement is in the module `Archimedean/Cocycle`.

## Proof

`NormalizedCocycleStatement` is the conjunction of
`NormalizedCocycleFor ℝ realParameterSystem` and
`NormalizedCocycleFor ℂ complexParameterSystem`. The proof pairs the two halves.

- **Over `ℝ`:** `realNormalizedCocycleFor` (module `Archimedean/RealLeviCocycle`). Every block is
  a Levi quotient of the principal series of the ordered characters of its Langlands parameter
  (module `Archimedean/RealRefinementQuotient`). The cocycle of the character blocks of
  `GL_1(ℝ)` (`realSingletonNormalizedCocycle`) descends along these quotient maps. The two
  normalizing scalars are compared at generic parameters (module
  `Archimedean/RealRefinementScalars`).
- **Over `ℂ`:** `complexNormalizedCocycleFor` (module `Archimedean/ComplexLeviCocycle`). It
  combines adjacent inversion on tuples of characters of `ℂˣ` (module
  `Archimedean/ComplexCharacterAdjacentInverse`) and the cocycle on character blocks (module
  `Archimedean/ComplexCharacterCocycle`). The result descends to arbitrary irreducible
  admissible blocks along the Levi distribution quotients `ComplexLeviQuotientData`.

The Markdown of each module describes its proof.

## Sources

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
§I.1, property (1), printed p. 607. J. Arthur, *Intertwining operators and residues I.
Weighted characters*, J. Funct. Anal. 84 (1989), Theorem 2.1, (R2), printed p. 28, and §3.
